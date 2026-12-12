"""Recombine the frozen arcsine exports to isolate each source of savings.

The inputs are independently verified, including every reconstructed variant.
No new lookup choices, optimizer calls or timing-dependent decisions are used.
"""

import argparse
import json
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge.k25.checker import BASELINE
from qforge.k25.replay import read_ops
from qforge.k25.verify_export import verify

ROOT = Path(__file__).resolve().parents[1]
KEYS = ("affine", "parity", "correction")


def split_blocks(data):
    lines = data.splitlines(keepends=True)
    out = [lines[:4]]
    for line in lines[4:]:
        if line.startswith(b"//"):
            out.append([])
        out[-1].append(line)
    return out


def control_bytes(raw):
    return b"".join(
        line
        for line in raw.splitlines(keepends=True)
        if line.startswith((b"m[0] = measure", b"if ("))
    )


def run(out=None):
    folder = ROOT / "certificates/asin25"
    ops = read_ops(folder / "ops.jsonl")
    old = (folder / "baseline.qasm").read_bytes()
    new = (folder / "circuit.qasm").read_bytes()
    c = json.loads((folder / "certificate.json").read_bytes())
    if (
        sha256(old).hexdigest() != BASELINE
        or sha256(new).hexdigest() != c["resources"]["qasm_sha256"]
    ):
        raise ValueError("unexpected source export")
    left = split_blocks(old)
    right = split_blocks(new)
    if [b[0] for b in left] != [b[0] for b in right] or left[0] != right[0]:
        raise ValueError("different macro boundaries")
    mask = [None]
    for index, block in enumerate(left[1:], 1):
        tag = ops[int(block[0].split()[1])][0]
        if tag in ("x", "cx", "z", "cz"):
            mask.append("affine")
        elif tag in ("hg", "unquad"):
            mask.append("parity" if tag == "hg" else "correction")
        elif right[index] == block:
            mask.append(None)
        else:
            raise ValueError("unexpected change outside the three rewrite families")
    if out:
        out.mkdir(parents=True)
    data = {}
    with TemporaryDirectory(prefix="qforge-ablation-", ignore_cleanup_errors=True) as scratch:
        temp = Path(scratch) / "trial.qasm"
        for bits in product([False, True], repeat=3):
            selected = [k for k, v in zip(KEYS, bits) if v]
            key = "+".join(selected) or "literal"
            src = b"".join(
                b"".join(b if m in selected else a) for a, b, m in zip(left, right, mask)
            )
            controls = control_bytes(src)
            if controls != control_bytes(new if bits[2] else old):
                raise ValueError("different measured or controlled instructions")
            if not any(bits) and src != old or all(bits) and src != new:
                raise ValueError("source changed")
            temp.write_bytes(src)
            record = verify(ops, temp)
            record["control_sha256"] = sha256(controls).hexdigest()
            data[key] = record
            if out:
                (out / (key + ".qasm")).write_bytes(src)
    return data


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--out", type=Path, help="Materialize all eight verified programs in a new folder"
    )
    p.add_argument("--compare", type=Path, help="Check every field against a saved record")
    args = p.parse_args()
    record = run(args.out)
    if args.compare and record != json.loads(args.compare.read_bytes()):
        raise ValueError("arcsine ablation drift")
    print(json.dumps(record, indent=2))
