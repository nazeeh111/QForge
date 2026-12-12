"""Replay the five published OpenQASM files without reading their macro programs."""

import argparse
import json
import os
import struct
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from primitive_paths import parse, require, resources, run

PINS = {
    "asin": "36c95a89baf5b7bacdab72fbc821a674a752511d64a8f4f3d4a25d369f51787d",
    "atan": "648bf8d32509d1f2ee71c51449ff16f16a165cdcb9bb666ab82bdac350f6a31f",
    "asin25": "f93659d31e99871ebfc9ba4368bfd05234fdf84b8992d17f0a6adffb5be0dcfa",
    "atan25": "051b4ab41002a2f639d0d2456faacd2a72e43705f59339ed61bd211f7db9124f",
}
S = 1 << 23
MODULUS = 1 << 25


def pinned(file, digest):
    raw = file.read_bytes()
    require(sha256(raw).hexdigest() == digest, f"changed {file.name}")
    return raw


def arcsine_values(folder, cert, cached):
    """Use the separately verified positive table. The digest binds all words."""
    if cached is not None:
        return pinned(cached, cert["positive_le32_sha256"])
    source = ROOT / "qforge/k25/grid.cpp"
    grid = folder / "grid.txt"
    pinned(grid, cert["grid_sha256"])
    with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        exe = Path(tmp) / "grid"
        words = Path(tmp) / "values.bin"
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", source, "-o", exe], check=True
        )
        subprocess.check_output([exe, grid, words])
        return pinned(words, cert["positive_le32_sha256"])


def angle(name, folder, cert, cached):
    if name == "asin25":
        buf = arcsine_values(folder, cert, cached)
        require(len(buf) == 4 * (S + 1), "arcsine coverage")
        return lambda x: struct.unpack_from("<I", buf, 4 * x)[0]
    require(name == "atan25" and cert["folded"], "expected folded arctangent")
    rows = cert["coefficients"]
    d, p, g = (cert[k] for k in ("offset_bits", "intercept_bits", "guard_bits"))

    def atan(x):
        i, u = divmod(x, 1 << d)
        c, b = rows[i]
        require(0 <= c < 1 << (24 + p), "signed arctangent intercept")
        return ((c << (g - p)) + b * u) >> g

    return atan


def planes(codes, k):
    """Transpose little-endian 32-bit words to integers holding one bit per lane."""
    bound = (1 << k) - 1
    n = len(codes)
    packed = struct.pack(f"<{n}I", *(x & bound for x in codes))
    masks = [int.from_bytes(bytes([v]) * n, "little") for v in (1, 3, 15)]
    bits = []
    for j in range(0, k, 8):
        group = int.from_bytes(packed[j // 8 :: 4], "little")
        for shift in range(min(k - j, 8)):
            # Collect adjacent selected bits into pairs, nibbles and bytes.
            x = (group >> shift) & masks[0]
            x = (x | (x >> 7)) & masks[1]
            x = (x | (x >> 14)) & masks[2]
            x |= x >> 28
            bits.append(int.from_bytes(x.to_bytes(n, "little")[::8], "little"))
    return bits


def adder(u, v):
    carry = 0
    result = []
    for a, b in zip(u, v, strict=True):
        result.append(a ^ b ^ carry)
        carry = (a & b) | ((a | b) & carry)
    return result


def batch(k, magnitudes, increments):
    """Both signs and both accumulator high bits. Zero is handled separately."""
    m = len(magnitudes)
    require(len(increments) == m and m > 0, "batch size")
    ones = (1 << (4 * m)) - 1

    def signed_pairs(values):
        signed = planes([*values, *(-x for x in values)], k)
        return [a | (a << (2 * m)) for a in signed]

    x = signed_pairs(magnitudes)
    z = signed_pairs(increments)
    b = accumulators(k, x, ones, ((1 << (2 * m)) - 1) << (2 * m))
    return b + x, adder(b, z) + x, 4 * m


def accumulators(k, x, ones, top):
    # The low k-1 input bits cover every code on [-S,S). Permute them
    # bijectively, then exercise both values of the borrowed accumulator bit.
    return [x[(i + 11) % (k - 1)] ^ (ones if (0x56A19B >> i) & 1 else 0) for i in range(k - 1)] + [
        top
    ]


def compare(n, ops, start, want, count):
    got = run(n, ops, start, count)
    require(got == want + [0] * (n - len(want)), "wrong sum, disturbed input or dirty workspace")


def cases(n, ops, k, triples):
    x, b, z = zip(*triples)
    initial = planes(b, k) + planes(x, k)
    expected = planes([a + c for a, c in zip(b, z)], k) + planes(x, k)
    compare(n, ops, initial, expected, len(triples))
    return len(triples)


def boundary(n, ops, positive):
    offsets = {
        0,
        1,
        2,
        3,
        63,
        64,
        65,
        8191,
        8192,
        8193,
        3252224,
        3932278,
        S - 1,
        S,
        S // 2,
        8077312,
        S // 2 - 1,
        S // 2 + 1,
    }
    triples = []
    for x in sorted(offsets | {-u for u in offsets}):
        z = positive(abs(x)) * (-1 if x < 0 else 1)
        for b in sorted(
            {
                0,
                1,
                2,
                MODULUS - 1,
                MODULUS // 2,
                MODULUS // 2 - 1,
                (-z) % MODULUS,
                (-z - 1) % MODULUS,
                (MODULUS // 2 - z) % MODULUS,
                (x * 2614321 + 251717) % MODULUS,
            }
        ):
            triples.append((x, b, z))
    return cases(n, ops, 25, triples)


def grid(n, ops, positive, step=1 << 14):
    require(0 < step <= S and S % step == 0, "invalid step")
    require(positive(0) == 0, "origin")
    zero = [0] * 25
    b = accumulators(25, zero, 3, 2)
    compare(n, ops, b + zero, b + zero, 2)
    count = 2
    for base in range(1, S + 1, step):
        x = range(base, base + step)
        start, want, size = batch(25, x, [positive(i) for i in x])
        try:
            compare(n, ops, start, want, size)
        except ValueError as e:
            raise ValueError(f"magnitudes {base}..{base + step - 1}: {e}") from e
        count += size
    require(count == 2 * (2 * S + 1), "incomplete wide grid")
    return count


def check(folder, name, cert, full, positive=None, baseline=False):
    costs = cert["baseline" if baseline else "resources"]
    digest = cert.get("qasm_sha256") or costs["qasm_sha256"]
    n, ops = parse(pinned(folder / ("baseline.qasm" if baseline else "circuit.qasm"), digest))
    counts = resources(n, ops)
    for key, value in counts.items():
        require(value == costs[key], f"resource mismatch: {key}")
    report = dict(qasm_sha256=digest, primitives=len(ops), measurements=counts["measurements"])
    if name in ("asin", "atan"):
        require(len(cert["table"]) == 64, "small table")
        triples = [(x, b, z) for x, z in enumerate(cert["table"]) for b in range(64)]
        report["cartesian_pairs"] = cases(n, ops, 6, triples)
    else:
        report["boundary_pairs"] = boundary(n, ops, positive)
        if full:
            report["paired_columns"] = grid(n, ops, positive)
            report["signed_inputs"] = 2 * S + 1
            report["distinct_accumulators"] = MODULUS
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--full",
        action="store_true",
        help="also exercise every wide input and accumulator value in pairs",
    )
    p.add_argument("--asin-values", type=Path, help="reuse the pinned positive little-endian grid")
    p.add_argument("--atan-bundle", type=Path, default=ROOT / "certificates/atan25")
    args = p.parse_args()
    report = {}
    for name, pin in PINS.items():
        folder = args.atan_bundle if name == "atan25" else ROOT / "certificates" / name
        cert = json.loads(pinned(folder / "certificate.json", pin))
        positive = angle(name, folder, cert, args.asin_values) if name.endswith("25") else None
        for literal in [False, True] if name == "asin25" else [False]:
            label = "literal" if literal else name
            start = perf_counter()
            report[label] = check(folder, name, cert, args.full, positive, literal)
            print(
                f"{label} verified in {perf_counter() - start:.2f} seconds",
                file=sys.stderr,
                flush=True,
            )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
