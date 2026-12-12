"""Bind the closed Lean local matrix dictionary to published OpenQASM bytes.

This script has no optimizer imports. The primary assembly verifier also
recomputes the exact columns for the actual submitted instructions.
"""

import json
import re
from collections import Counter
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "proof-real/LocalGates.lean"
PHASES = {1: "t", 2: "s", 6: "sdg", 7: "tdg"}


def dictionary(source):
    body = source.split("def gates : Macro → List Op\n", 1)[1].split("\ndef mulBits", 1)[0]
    result = {}
    for tag, expr in re.findall(r"\| \.(\w+) => \[([^]]+)\]", body):
        ops = []
        for token in expr.split(","):
            kind, *args = token.strip().split()
            wires = list(map(int, args))
            name = kind.removeprefix(".")
            if name == "phase":
                name = PHASES[wires.pop()]
            if name not in ("h", "cx", "x", "s", "sdg", "t", "tdg") or len(wires) != (
                2 if name == "cx" else 1
            ):
                raise ValueError("unexpected gate syntax")
            ops.append((name, *wires))
        key = "and" if tag == "make" else tag
        if key in result:
            raise ValueError("repeated gate definition")
        result[key] = ops
    if set(result) != {"and", "ccx", "r0", "r1", "x", "cx"}:
        raise ValueError("incomplete Lean dictionary")
    return result


def render(ops, block):
    name, *w = block
    if name == "unand":
        a, b, t = w
        return [
            f"h q[{t}];",
            f"m[0] = measure q[{t}];",
            f"if (m == 1) {{ cz q[{a}], q[{b}]; }}",
            f"if (m == 1) {{ x q[{t}]; }}",
        ]
    return [kind + " " + ", ".join(f"q[{w[i]}]" for i in ix) + ";" for kind, *ix in ops[name]]


def generated(ops, folder):
    ir = json.loads((folder / "circuit.json").read_bytes())
    body = ["OPENQASM 3.0;", 'include "stdgates.inc";', f"qubit[{ir['qubits']}] q;"]
    if any(g[0] == "unand" for g in ir["ops"]):
        body.append("bit[1] m;")
    for i, block in enumerate(ir["ops"]):
        body.append(f"// {i}")
        body.extend(render(ops, block))
    if ("\n".join(body) + "\n").encode("ascii") != (folder / "circuit.qasm").read_bytes():
        raise ValueError("OpenQASM disagrees with the Lean dictionary: " + folder.name)
    return Counter(g[0] for g in ir["ops"])


def released(ops, folder):
    stream = (folder / "ops.jsonl").read_bytes()
    if (
        sha256(stream).hexdigest()
        != "54f84d4834af6a2f14e65f6e686d7d5cc83a39f9b0e55d502a205ad98ff7f947"
    ):
        raise ValueError("release stream drift")
    target = {
        i: block
        for i, line in enumerate(stream.splitlines())
        if (block := json.loads(line))[0] in ("and", "unand")
    }
    for file in ("baseline.qasm", "circuit.qasm"):
        lines = (folder / file).read_text().splitlines()
        starts = [i for i, line in enumerate(lines) if line.startswith("//")] + [len(lines)]
        seen = set()
        for begin, end in zip(starts, starts[1:]):
            _, offset, count = lines[begin].split()
            i = int(offset)
            if i in target:
                if i in seen or count != "1" or lines[begin + 1 : end] != render(ops, target[i]):
                    raise ValueError("different AND template")
                seen.add(i)
        if seen != target.keys():
            raise ValueError("missing release AND blocks")
    return Counter(v[0] for v in target.values())


def main():
    ops = dictionary(LIBRARY.read_text())
    for name in ("asin", "atan", "atan25"):
        print(name, dict(generated(ops, ROOT / "certificates" / name)))
    print("asin25 per export", dict(released(ops, ROOT / "certificates/asin25")))


if __name__ == "__main__":
    main()
