"""Check both K25 exports against a fixed Op102 stream. No optimizer imports.

Affine permutations and their signs are compared as Boolean polynomials,
including the constant. The verifier compares the signed parity visits of each
H gadget, the two measurement branches and the exact 4T matrix on clean inputs.
"""

import argparse
import json
import re
import time
from collections import Counter
from hashlib import sha256
from pathlib import Path

from qforge.check import exact_block, need, resources

from .extract import PIN
from .replay import EXPECTED, read_ops

PAT = re.compile(
    r"(h|x|z|s|sdg|t|tdg|cx|cz|m\[0\] = measure) "
    r"q\[(0|[1-9][0-9]?)\](?:, q\[(0|[1-9][0-9]?)\])?;"
)


def parse(line):
    conditional = re.fullmatch(r"if \(m == 1\) \{ (.*) \}", line)
    m = PAT.fullmatch(conditional[1] if conditional else line)
    need(m is not None, "foreign syntax")
    op = m[1].replace("m[0] = measure", "measure")
    if conditional:
        op = "if_" + op
    ix = tuple(int(x) for x in m.groups()[1:] if x is not None)
    need(
        len(ix) == (2 if op in ("cx", "cz", "if_cx", "if_cz") else 1) and len(set(ix)) == len(ix),
        "gate footprint",
    )
    return (op, *ix)


def signature(gates):
    # Each wire is a set of variables with a distinguished constant 1.
    # Phase monomials are frozensets because x*x=x. The empty set is 1.
    wire = [{i} for i in range(100)]
    signs = set()
    for op, *wires in gates:
        if op == "x":
            wire[wires[0]] ^= {-1}
        elif op == "cx":
            wire[wires[1]] ^= wire[wires[0]]
        elif op in ("z", "cz"):
            for i in wire[wires[0]]:
                for j in wire[wires[1]] if op == "cz" else {-1}:
                    key = frozenset([i, j]) - {-1}
                    if key in signs:
                        signs.remove(key)
                    else:
                        signs.add(key)
        else:
            raise ValueError("expected affine/sign operation")
    return wire, signs


def gadget(g, actual):
    _, t, pos, neg, c, l = g
    need(len(pos) == len(neg), "path imbalance")
    need(actual[:1] == [("h", t)] and actual[-2:] == [("h", t), ("sdg", t)], "H endpoints")
    # Compare as a multiset, independently of the route or a choice of controls.
    current, parity = set(), set()
    target = Counter()
    for steps, kind in [(pos, "t"), (neg, "tdg")]:
        for constant, ws in steps:
            for w in ws:
                need(0 <= w < 100 and w != t, "gadget wire")
                current ^= {w}
            if constant:
                current ^= {-1}
            parity ^= current
            target[(kind, frozenset(current))] += 1
    for w in l:
        need(0 <= w < 100 and w != t, "undo wire")
        current ^= {w}
    if c:
        current ^= {-1}
    need(not current and not parity, "invalid final toggle or odd phase")
    # Follow every affine control transformation. H splits the target
    # into two paths. Each T or T-dagger sees exactly the path bit XOR
    # an affine form, and the final basis change must be the identity.
    wires = [{j} for j in range(100)]
    for kind, *w in actual[1:-2]:
        if kind in ("t", "tdg"):
            need(w[0] == t and t in wires[t], "wrong phase path")
            target[(kind, frozenset(wires[t] - {t}))] -= 1
        elif kind == "x":
            wires[w[0]] ^= {-1}
        elif kind == "cx":
            need(w[0] != t, "path as control")
            wires[w[1]] ^= wires[w[0]]
        else:
            raise ValueError("unknown H gadget operation")
    need(
        all(v == {j} for j, v in enumerate(wires)) and not any(target.values()),
        "path phase mismatch",
    )


def match(block, actual):
    k, *args = block[0]
    if k in ("x", "cx", "z", "cz"):
        need(signature(block) == signature(actual), "affine or quadratic phase mismatch")
        return
    need(len(block) == 1, "unexpected composite")
    if k == "hg":
        gadget(block[0], actual)
    elif k == "and":
        need(len(set(args)) == 3 and all(0 <= i < 100 for i in args), "AND operands")
        exact_block("and", tuple((op, *(args.index(i) for i in w)) for op, *w in actual))
    elif k in ("unand", "unquad"):
        # m=0 has no correction. m=1 must contribute (-1)^f and X_t.
        t = args[-1]
        need(actual[:2] == [("h", t), ("measure", t)], "missing X-basis measurement")
        need(all(op[0].startswith("if_") for op in actual[2:]), "uncontrolled fixup")
        got = [(op[3:], *w) for op, *w in actual[2:]]
        edges, lin = ([args[:2]], []) if k == "unand" else args[:2]
        wanted = [("cz", a, b) for a, b in edges] + [("z", w) for w in lin] + [("x", t)]
        need(signature(got) == signature(wanted), "incorrect correction")
    else:
        raise ValueError(k)


def verify(ops, path):
    raw = path.read_bytes()
    need(raw.endswith(b"\n") and all(i == 10 or 32 <= i < 127 for i in raw), "unexpected bytes")
    lines = raw.decode("ascii").splitlines()
    need(
        lines[:4] == ["OPENQASM 3.0;", 'include "stdgates.inc";', "qubit[100] q;", "bit[1] m;"],
        "wrong declarations",
    )
    i, j = 0, 4
    gates = []
    per_type = Counter()
    while j < len(lines):
        m = re.fullmatch(r"// ([0-9]+) ([0-9]+)", lines[j])
        need(m and int(m[1]) == i and 0 < int(m[2]) <= len(ops) - i, "missing macro boundary")
        count = int(m[2])
        j += 1
        part = []
        while j < len(lines) and not lines[j].startswith("//"):
            part.append(parse(lines[j]))
            j += 1
        match(ops[i : i + count], part)
        k = ops[i][0]
        per_type["affine" if k in ("cx", "x", "z", "cz") else k] += len(part)
        i += count
        gates.extend(part)
    need(i == len(ops), "incomplete export")
    cost = resources(100, gates)
    # Feedforward is counted both as dependent primitives and decisions.
    cost["feedforward"] = sum(v for name, v in cost["counts"].items() if name.startswith("if_"))
    cost["decisions"] = cost["measurements"]
    cost["by_macro"] = dict(per_type)
    need(cost["t"] == 3698 and cost["logical_qubits"] == 100, "published resources")
    return dict(qasm_sha256=sha256(raw).hexdigest(), **cost)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("ops", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    start = time.perf_counter()
    ops = read_ops(args.ops)
    record = dict(pin=PIN, ops_sha256=EXPECTED, macros=dict(Counter(g[0] for g in ops)))
    for name in ("baseline", "optimized"):
        record[name] = verify(ops, args.out / (name + ".qasm"))
    record["seconds"] = time.perf_counter() - start
    print(json.dumps(record, indent=2))
    (args.out / "cost.json").write_text(json.dumps(record, indent=2) + "\n")
