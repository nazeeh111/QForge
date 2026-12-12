"""Independent complex-amplitude checks using the public QLOOM interpreter."""

import json
from hashlib import sha256

import numpy as np
from qloom.verify import evolve

from qforge import check, lower
from qforge.compiler import search


def run(seq, n, columns):
    return evolve([dict(gate=g, qubits=list(w), params=[]) for g, *w in seq], n, columns)


def local():
    results = {}
    basis = np.eye(8, dtype=complex)
    for name in ("ccx", "r0", "r1", "and"):
        columns = 4 if name == "and" else 8
        ref = np.zeros((8, columns), dtype=complex)
        for i in range(columns):
            j = i ^ 4 if i % 4 == 3 else i
            negative = (name == "r0" and i == 7) or (name == "r1" and i == 3)
            ref[j, i] = -1 if negative else 1
        observed = run(lower.expand((name, 0, 1, 2)), 3, basis[:, :columns])
        results[name] = float(np.max(np.abs(observed - ref)))
    # Branch Kraus maps, retaining the factor 1/sqrt(2) in both outcomes.
    computed = basis[:, [0, 1, 2, 7]]
    post = run([("h", 2)], 3, computed)
    for m in (0, 1):
        branch = post.copy()
        branch[np.arange(8) // 4 != m, :] = 0
        if m:
            branch = run([("cz", 0, 1), ("x", 2)], 3, branch)
        results[f"erase_{m}"] = float(np.max(np.abs(branch - basis[:, :4] / np.sqrt(2))))
    return results


def global_check(name):
    spec = dict(
        function=name,
        bits=3,
        domain=["-1", "1"],
        tolerance="1/4",
        workspace=5,
        budget=12,
        model="unitary",
        objective="t",
    )
    files = search(spec)
    ir = json.loads(files["circuit.json"])
    cert = json.loads(files["certificate.json"])
    n = ir["qubits"]
    # Read the actual program text using a deliberately small second decoder.
    text = files["circuit.qasm"].decode()
    seq = []
    for line in text.splitlines()[3:]:
        if line.startswith("//"):
            continue
        op, operands = line.rstrip(";").split(" ", 1)
        seq.append((op, *[int(w.strip()[2:-1]) for w in operands.split(",")]))
    initial = np.zeros((1 << n, 64), dtype=complex)
    initial[:64] = np.eye(64)
    expected = np.zeros_like(initial)
    for i in range(64):
        x, b = divmod(i, 8)
        j = 8 * x + (b + cert["table"][x]) % 8
        expected[j, i] = 1
    actual = run(seq, n, initial)
    rng = np.random.default_rng(723)
    states = rng.normal(size=(64, 8)) + 1j * rng.normal(size=(64, 8))
    states /= np.linalg.norm(states, axis=0)
    return dict(
        spec=spec,
        qubits=n,
        columns=64,
        superpositions=8,
        qasm_sha256=sha256(files["circuit.qasm"]).hexdigest(),
        max_column_error=float(np.max(np.abs(actual - expected))),
        max_state_error=float(np.max(np.abs(actual @ states - expected @ states))),
    )


def main():
    blocks = local()
    pair = [global_check(f) for f in ("asin", "atan")]
    largest = max(
        [*blocks.values()] + [max(r["max_column_error"], r["max_state_error"]) for r in pair]
    )
    check.need(largest < 1e-10, "QLOOM disagreement")
    print(json.dumps(dict(blocks=blocks, oracles=pair, cutoff="1e-10"), indent=2))


if __name__ == "__main__":
    main()
