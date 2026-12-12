"""Reconstruct the ordered primitive program and schedule from a Qiskit import.

No compiler or QForge parser imports. The independent check compares operands
as well as gate names. It does not validate the physical behavior of Qiskit.
"""

import argparse
import json
import re
from collections import Counter
from hashlib import sha256
from pathlib import Path

from qiskit_qasm3_import import parse

PLAIN = {"x", "z", "h", "t", "tdg", "s", "sdg", "cx", "cz", "measure"}


def imported(circuit):
    """Resolve block-local bit indices through the parent's actual arguments."""
    if circuit.global_phase != 0 or circuit.num_clbits > 1:
        raise ValueError("unexpected phase or classical width")
    if (
        len(circuit.qregs) != 1
        or circuit.qregs[0].name != "q"
        or list(circuit.qregs[0]) != circuit.qubits
    ):
        raise ValueError("unknown quantum register")
    if circuit.num_clbits and (
        len(circuit.cregs) != 1
        or circuit.cregs[0].name != "m"
        or list(circuit.cregs[0]) != circuit.clbits
    ):
        raise ValueError("unknown classical register")
    index = {bit: i for i, bit in enumerate(circuit.qubits)}
    for item in circuit.data:
        g = item.operation
        wires = tuple(index[q] for q in item.qubits)
        if g.name == "if_else":
            if (
                len(g.blocks) != 1
                or not circuit.cregs
                or g.condition != (circuit.cregs[0], 1)
                or list(item.clbits) != circuit.clbits
            ):
                raise ValueError("unknown conditional")
            body = g.blocks[0]
            if len(body.data) != 1 or body.global_phase != 0 or body.num_qubits != len(wires):
                raise ValueError("unexpected conditional body")
            child = body.data[0]
            name = child.operation.name
            if child.clbits or child.operation.params or name not in ("x", "z", "cx", "cz"):
                raise ValueError("unknown correction")
            yield "if_" + name, tuple(wires[body.find_bit(q).index] for q in child.qubits)
        else:
            if g.params or g.name not in PLAIN:
                raise ValueError("unknown primitive")
            if g.name == "measure":
                if len(item.clbits) != 1 or list(item.clbits) != circuit.clbits:
                    raise ValueError("wrong measurement target")
            elif item.clbits:
                raise ValueError("unexpected classical argument")
            yield g.name, wires


def reconstruct(circuit, text):
    """Check every non-comment line and recount on the imported wire graph."""
    n = circuit.num_qubits
    header = ["OPENQASM 3.0;", 'include "stdgates.inc";', f"qubit[{n}] q;"]
    if circuit.num_clbits:
        header.append("bit[1] m;")
    lines = iter(text.splitlines())
    if [next(lines, None) for _ in header] != header:
        raise ValueError("wrong declarations")
    source = (line for line in lines if not re.fullmatch(r"// [0-9]+(?: [0-9]+)?", line))
    counts = Counter()
    # Store the ordinary and T-only critical paths at each quantum/classical bit.
    clocks = [(0, 0)] * (n + 1)
    for pos, (name, wires) in enumerate(imported(circuit)):
        operands = ", ".join(f"q[{i}]" for i in wires)
        dependent = name.startswith("if_")
        if dependent:
            statement = f"if (m == 1) {{ {name[3:]} {operands}; }}"
        elif name == "measure":
            statement = f"m[0] = measure {operands};"
        else:
            statement = f"{name} {operands};"
        if next(source, None) != statement:
            raise ValueError(f"operation or operand mismatch at primitive {pos}")
        counts[name] += 1
        touched = (*wires, n) if dependent or name == "measure" else wires
        d, t = (max(values) for values in zip(*(clocks[i] for i in touched)))
        for i in touched:
            clocks[i] = (d + 1, t + int(name in ("t", "tdg")))
    if next(source, None) is not None:
        raise ValueError("trailing operation")
    return dict(
        logical_qubits=n,
        counts=dict(counts),
        gates=sum(counts.values()),
        t=counts["t"] + counts["tdg"],
        measurements=counts["measure"],
        feedforward=sum(v for k, v in counts.items() if k.startswith("if_")),
        depth=max(d for d, _ in clocks),
        t_depth=max(t for _, t in clocks),
    )


def inspect(path, expected):
    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    if digest != expected["qasm_sha256"]:
        raise ValueError("unbound assembly")
    text = raw.decode("ascii")
    circuit = parse(text)
    report = reconstruct(circuit, text)
    for field, value in report.items():
        if value != expected[field]:
            raise ValueError(f"imported {field} differs from certificate")
    del report["counts"]
    return dict(report, clbits=circuit.num_clbits, qasm_sha256=digest)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference", type=Path)
    p.add_argument("--all", action="store_true", help="include both 25-bit bundles")
    args = p.parse_args()
    examples = ("asin", "atan", "atan25", "asin25") if args.all else ("asin", "atan")
    for name in examples:
        folder = Path("certificates") / name
        proof = json.loads((folder / "certificate.json").read_text())
        cost = dict(proof["resources"])
        if name != "asin25":
            cost["qasm_sha256"] = proof["qasm_sha256"]
        print(name, inspect(folder / "circuit.qasm", cost), flush=True)
        if name == "asin25":
            print("literal", inspect(folder / "baseline.qasm", proof["baseline"]), flush=True)
    if args.reference:
        cost = json.loads((args.reference / "cost.json").read_text())
        for name in ("optimized", "baseline"):
            print(name, inspect(args.reference / (name + ".qasm"), cost[name]), flush=True)
