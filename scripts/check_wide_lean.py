"""Match Lean's evaluated arctangent program against every emitted instruction.

Only the standard library is used. The caller also audits the imported proof
roots and verifies the circuit and assembly against the original specification.
"""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "certificates/atan25/circuit.json"


def binding(stream, circuit):
    ir = json.loads(circuit)
    if ir["qubits"] != 100 or len(ir["ops"]) != 59600:
        raise ValueError("unexpected 25-bit dimensions")
    expected = bytearray()
    for op in ir["ops"]:
        tag, *wires = op
        if tag not in {"x", "cx", "ccx", "and", "unand", "r0", "r1"}:
            raise ValueError("unknown instruction")
        if (
            len(wires) != {"x": 1, "cx": 2}.get(tag, 3)
            or not all(type(i) is int and 0 <= i < 100 for i in wires)
            or len(set(wires)) != len(wires)
        ):
            raise ValueError("invalid operands")
        expected.extend((" ".join(map(str, op)) + "\n").encode("ascii"))
    if stream != expected:
        raise ValueError("evaluated Lean gate stream and published circuit differ")
    return {
        "gates": len(ir["ops"]),
        "stream_sha256": hashlib.sha256(stream).hexdigest(),
        "circuit_sha256": hashlib.sha256(circuit).hexdigest(),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stream", type=Path, help="Use an already evaluated export instead of Lake")
    p.add_argument("--circuit", type=Path, default=EXAMPLE)
    args = p.parse_args()
    if args.stream is not None:
        data = args.stream.read_bytes()
    else:
        data = subprocess.check_output(
            ["lake", "env", "lean", "-s", "65536", "--run", "ExportAtan.lean"],
            cwd=ROOT / "proof-real",
        )
    print("LEAN_ARCTANGENT", json.dumps(binding(data, args.circuit.read_bytes()), sort_keys=True))


if __name__ == "__main__":
    main()
