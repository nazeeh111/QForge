"""Third-party import and operation-count check for a QForge OpenQASM export."""

import argparse
import json
from collections import Counter
from pathlib import Path

from qiskit_qasm3_import import parse


def inspect(path, expected):
    circuit = parse(path.read_text())
    by_name = Counter()
    if circuit.num_qubits != expected["logical_qubits"] or circuit.num_clbits != int(
        expected["measurements"] > 0
    ):
        raise ValueError("register mismatch")
    for item in circuit.data:
        g = item.operation
        if g.name == "if_else":
            if len(g.blocks) != 1 or len(g.blocks[0].data) != 1 or g.condition[1] != 1:
                raise ValueError("unknown conditional")
            by_name["if_" + g.blocks[0].data[0].operation.name] += 1
        else:
            by_name[g.name] += 1
    if dict(by_name) != expected["counts"]:
        raise ValueError((dict(by_name), expected["counts"]))
    return {
        "qubits": circuit.num_qubits,
        "clbits": circuit.num_clbits,
        "ops": sum(by_name.values()),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference", type=Path)
    p.add_argument("--all", action="store_true", help="include both 25-bit bundles")
    args = p.parse_args()
    for name in ("asin", "atan"):
        folder = Path("certificates") / name
        cost = json.loads((folder / "certificate.json").read_text())["resources"]
        print(name, inspect(folder / "circuit.qasm", cost), flush=True)
    if args.all:
        for name in ("atan25", "asin25"):
            folder = Path("certificates") / name
            proof = json.loads((folder / "certificate.json").read_text())
            print(name, inspect(folder / "circuit.qasm", proof["resources"]), flush=True)
            if name == "asin25":
                print("literal", inspect(folder / "baseline.qasm", proof["baseline"]), flush=True)
    if args.reference:
        cost = json.loads((args.reference / "cost.json").read_text())
        for name in ("optimized", "baseline"):
            print(name, inspect(args.reference / (name + ".qasm"), cost[name]), flush=True)
