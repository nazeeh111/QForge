"""Independent, deliberately narrow parser for the published Gate/Seq literals.

This is a cross-check on Lean's output, not a Lean evaluator. The input must be
the exact pinned revision. Unknown syntax is an error, never an ignored gate.
"""

import argparse
import json
import re
from hashlib import sha256
from pathlib import Path

from .extract import data_slice, validate

OPS = {
    "mkAnd": ("and", 3),
    "mkUnand": ("unand", 3),
    "mkCX": ("cx", 2),
    "mkX": ("x", 1),
    ".hGadget": ("hg", 5),
    ".unquad": ("unquad", 3),
    ".cz": ("cz", 2),
    ".z": ("z", 1),
}


def literal(expr):
    tokens = re.findall(r"\.?\w+|[^\s]", expr)[::-1]

    def atom():
        item = tokens.pop()
        if item in ("[", "("):
            end = "]" if item == "[" else ")"
            parts = []
            while tokens[-1] != end:
                parts.append(atom())
                if tokens[-1] != end and tokens.pop() != ",":
                    raise ValueError("missing comma")
            tokens.pop()
            return parts
        if item.isdigit():
            return int(item)
        if item in ("true", "false"):
            return item == "true"
        op, argc = OPS[item]
        return [op] + [atom() for _ in range(argc)]

    value = atom()
    if tokens:
        raise ValueError(f"unexpected suffix {tokens[-6:]}")
    return value


def stream(src):
    text = data_slice(src)
    env = {}
    for decl in re.split(r"(?m)^def ", text):
        match = re.fullmatch(
            r"(\w+) : List (?:Nat|Op102|\(List Op102\)) :=\s*(.*)", decl.strip(), re.S
        )
        if not match:
            continue
        key, rhs = match.groups()
        result = []
        for term in re.split(r"\s*\+\+\s*", rhs):
            if term.startswith("["):
                part = literal(term)
            elif term.startswith("rangeList "):
                _, start, count = term.split()
                part = list(range(int(start), int(start) + int(count)))
            elif term.endswith(".flatten"):
                part = [x for seq in env[term[:-8]] for x in seq]
            elif term.startswith("revOps "):
                part = env[term.split()[1]][::-1]
                if any(op[0] != "cx" for op in part):
                    raise ValueError("unsupported reversal")
            elif term.endswith(".map (mkCX 49)"):
                part = [["cx", 49, t] for t in env[term.split(".")[0]]]
            elif term == "s5_2PreControls.map (fun c => mkCX c 47)":
                part = [["cx", c, 47] for c in env["s5_2PreControls"]]
            elif term == "b_lo4_w.map mkX":
                part = [["x", q] for q in env["b_lo4_w"]]
            else:
                part = env[term]
            result.extend(part)
        env[key] = result
    return env["fullK25Ops"]


def serialized(ops):
    return "".join(json.dumps(op, separators=(",", ":")) + "\n" for op in ops).encode()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repo", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    ops = stream(validate(args.repo))
    data = serialized(ops)
    args.out.mkdir(exist_ok=True, parents=True)
    (args.out / "parsed.jsonl").write_bytes(data)
    print(len(ops), sha256(data).hexdigest())
