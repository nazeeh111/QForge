"""Compare normal forms with the actual pinned DynamicCircuit emitter.

One route reads the upstream primitive program and its classical
predicates directly. The other reads the committed QASM, expands its
CZ, S-dagger and T-dagger instructions, and restores the upstream
sequence. An independent Lean rendering checks both texts as well.
"""

import argparse
import json
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_rewrites import HEADER, blocks
from primitive_paths import parse, require, resources

BASE = ROOT / "certificates/asin25"
PINS = {
    "literal": "e285f0589ae41759c554205049a33ce729e2e27bdea5b8e5bceceb0f490a06f5",
    "fixed": "49679b42df609e03675497be3c9d046f42d128f2a36e309fb21422c4b1e44ac9",
    "optimized": "c1a9cbf9c448dc00b375c74a61c52510ce11c22418c33e445fc3d0b5237333c4",
}


def expansion(op):
    tag, a, b, controlled = op
    if tag == "cz":
        return [
            ("s", a, a, controlled),
            ("s", b, b, controlled),
            ("cx", a, b, controlled),
            ("s", b, b, controlled),
            ("z", b, b, controlled),
            ("cx", a, b, controlled),
        ]
    if tag == "sdg":
        return [("s", a, a, controlled), ("z", a, a, controlled)]
    if tag == "tdg":
        return [
            ("z", a, a, controlled),
            ("s", a, a, controlled),
            ("t", a, a, controlled),
        ]
    require(tag in {"s", "t", "h", "cx", "x", "z", "measure"}, "foreign primitive")
    return [op]


def line(op):
    tag, a, b, ctrl = op
    if tag == "measure":
        tag = "m[0] = measure"
    args = f"q[{a}], q[{b}]" if tag in {"cx", "cz"} else f"q[{a}]"
    result = f"{tag} {args};"
    return f"if (m == 1) {{ {result} }}" if ctrl else result


def commands(ops):
    return "".join(f"{int(ctrl)} {tag} {a} {b}\n" for tag, a, b, ctrl in ops).encode(
        "ascii"
    )


def body(ops):
    return "".join(line(op) + "\n" for op in ops).encode("ascii")


def interleaved(ops):
    return "".join(
        "@" + line(op) + "\n" + "".join(line(g) + "\n" for g in expansion(op))
        for op in ops
    ).encode("ascii")


def require_equal(text, expected, label):
    if text != expected:
        pos = next(
            (i for i, pair in enumerate(zip(text, expected)) if pair[0] != pair[1]),
            min(len(text), len(expected)),
        )
        raise ValueError(
            f"{label} changed at line {expected.count(bytes([10]), 0, pos) + 1}"
        )


def audit(raw, name, upstream=None):
    normalized = sha256(raw).hexdigest()
    require(name in PINS and normalized == PINS[name], "unreviewed assembly")
    n, ops = parse(raw)
    require(n == 100, "wire count")
    text = b"".join(l for l in raw.splitlines(keepends=True) if not l.startswith(b"//"))
    header = b'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[100] q;\nbit[1] m;\n'
    require_equal(text, header + body(ops), "normalized text")
    flat = [item for op in ops for item in expansion(op)]
    plain = body(flat)
    if upstream is not None:
        require(name == "literal", "upstream comparison needs the literal file")
        require_equal(upstream, plain, "upstream primitive sequence")
    cost = resources(n, flat)
    require(cost["measurements"] == 834 and cost["t"] == 3698, "upstream charges")
    return ops, {
        "normalized_sha256": normalized,
        "expanded_sha256": sha256(plain).hexdigest(),
        "normalized_size": len(ops),
        "expanded": cost,
    }


def fixed_controls(a, b):
    lines = HEADER.copy()
    for (tag, ls), (other, rs) in zip(blocks(a), blocks(b), strict=True):
        require(tag == other, "context alignment")
        lines.append(tag)
        lines.extend(ls if any(line.startswith("if ") for line in ls) else rs)
    return ("\n".join(lines) + "\n").encode("ascii")


def validate_cost(raw, ablation, summaries):
    require(
        sha256(raw).hexdigest()
        == "f93659d31e99871ebfc9ba4368bfd05234fdf84b8992d17f0a6adffb5be0dcfa",
        "unreviewed arcsine certificate",
    )
    require(
        sha256(ablation).hexdigest()
        == "7b4aa27cbd1ffc4cec3a07d8b8dbb97475b5c3fe627f2d60a3371135a13d0a6e",
        "unreviewed ablation",
    )
    report = json.loads(raw)
    records = json.loads(ablation)
    saved = [report["baseline"], records["affine+parity"], report["resources"]]
    for (ops, data), expected in zip(summaries, saved, strict=True):
        require(data["normalized_sha256"] == expected["qasm_sha256"], "unbound cost")
        for field, value in resources(100, ops).items():
            require(expected[field] == value, f"incorrect normalized {field}")

    def control_bytes(ops):
        return body(
            g for op in ops if op[3] or op[0] == "measure" for g in expansion(op)
        )

    require_equal(
        control_bytes(summaries[0][0]), control_bytes(summaries[1][0]), "fixed controls"
    )


def artifacts(upstream=None):
    a = (BASE / "baseline.qasm").read_bytes()
    b = (BASE / "circuit.qasm").read_bytes()
    pairs = [
        audit(a, "literal", upstream),
        audit(fixed_controls(a, b), "fixed"),
        audit(b, "optimized"),
    ]
    validate_cost(
        (BASE / "certificate.json").read_bytes(),
        (ROOT / "results/asin_ablation.json").read_bytes(),
        pairs,
    )
    return pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    p = parser.add_mutually_exclusive_group()
    p.add_argument("--upstream", type=Path, help="stdout of reference/Dynamic.lean")
    p.add_argument("--stream", type=Path, help="stdout of ExportNormalize.lean")
    p.add_argument(
        "--source", action="store_true", help="only check the assembly and rule counts"
    )
    args = parser.parse_args()
    pairs = artifacts(args.upstream.read_bytes() if args.upstream else None)
    report = {name: row for name, (_, row) in zip(PINS, pairs, strict=True)}
    if not args.source and not args.upstream:
        ops = [op for seq, _ in pairs for op in seq]
        stream = (
            args.stream.read_bytes()
            if args.stream
            else subprocess.check_output(
                ["lake", "env", "lean", "-s", "65536", "--run", "ExportNormalize.lean"],
                cwd=ROOT / "proof-real",
                input=commands(ops),
            )
        )
        require_equal(stream, interleaved(ops), "Lean expansion")
        report["stream_sha256"] = sha256(stream).hexdigest()
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
