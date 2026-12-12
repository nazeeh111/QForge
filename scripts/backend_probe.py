"""Prepare, apply and read out the published oracles in an independent simulator.

The ring inputs here are fixed endpoint witnesses, including wraparound.
The phase experiment interferes two outputs. Only the verifier harness adds
gates before and after the original imported operations. No circuit synthesis,
transpilation or schedule is requested. These are finite numerical probes.
"""

import argparse
import json
import sys
from hashlib import sha256
from importlib.metadata import version
from pathlib import Path

from qiskit import ClassicalRegister, QuantumCircuit
from qiskit_qasm3_import import parse

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from qasm import reconstruct

# k, grid scale, positive and negative endpoint increments, and half-scale
# increment. The small atan table uses different roundings on the two sides.
CASES = {
    "asin": (6, 16, 25, -25, 8),
    "atan": (6, 16, 12, -13, 7),
    "asin25": (25, 8388608, 13176795, -13176795, 4392265),
    "literal": (25, 8388608, 13176795, -13176795, 4392265),
    "atan25": (25, 8388608, 6588397, -6588397, 3889358),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load(name):
    base = name == "literal"
    folder = ROOT / "certificates" / ("asin25" if base else name)
    proof = json.loads((folder / "certificate.json").read_bytes())
    cost = proof["baseline" if base else "resources"]
    raw = (folder / ("baseline.qasm" if base else "circuit.qasm")).read_bytes()
    digest = sha256(raw).hexdigest()
    require(
        digest == cost.get("qasm_sha256", proof.get("qasm_sha256")), "unbound program"
    )
    text = raw.decode("ascii")
    qc = parse(text)
    report = reconstruct(qc, text)
    require(all(v == cost[k] for k, v in report.items()), "reconstructed cost mismatch")
    return qc, digest


def word(k, x, b):
    mask = (1 << k) - 1
    return ((x & mask) << k) | (b & mask)


def set_bits(w):
    while w:
        index = (w & -w).bit_length() - 1
        yield index
        w ^= 1 << index


def prepare(n, u, v=None):
    """Map zero to |u> or (|u> + i|v>)/sqrt(2)."""
    circ = QuantumCircuit(n)
    if v is not None:
        require(u != v, "indistinguishable pair")
        pivot, *others = set_bits(u ^ v)
        circ.h(pivot)
        circ.s(pivot)
        for j in others:
            circ.cx(pivot, j)
    for j in set_bits(u):
        circ.x(j)
    return circ


def experiment(qc, case, kind):
    n = qc.num_qubits
    k, scale, pos, neg, half = case
    mask = (1 << k) - 1
    if kind == "basis":
        # No output decoder. Read all data, input and clean scratch bits.
        before = prepare(n, word(k, scale // 2, mask))
        expected = word(k, scale // 2, mask + half)
        after = QuantumCircuit(n)
    else:
        require(kind in ("interfere", "injected_z"), "unknown experiment")
        # Different input and accumulator in the two components. Both
        # endpoint additions cross a modular boundary.
        u, v = word(k, scale, mask), word(k, -scale, 0)
        a, b = word(k, scale, mask + pos), word(k, -scale, neg)
        before = prepare(n, u, v)
        after = prepare(n, a, b).inverse()
        expected = 0
        if kind == "injected_z":
            # The input sign bit differs. An extra Z on it causes complete
            # destructive interference at zero without changing either word.
            extra = QuantumCircuit(n)
            extra.z(2 * k - 1)
            after = extra.compose(after)
            expected = (a ^ b) & -(a ^ b)
    body = qc.compose(before, front=True)
    body.compose(after, inplace=True)
    out = ClassicalRegister(n, "out")
    body.add_register(out)
    body.measure(body.qubits, out)
    return body, expected


def check_readout(counts, n, bits, shots, expected):
    seen = 0
    for key, count in counts.items():
        groups = key.split()
        require(len(groups) == bits + 1 and len(groups[0]) == n, "classical layout")
        require(set("".join(groups)) <= {"0", "1"}, "non-binary readout")
        if bits:
            require(len(groups[1]) == 1, "measurement bit")
        got = int(groups[0], 2)
        require(got == expected, f"wrong result {got:#x}, expected {expected:#x}")
        seen += count
    require(seen == shots, "missing shots")


def simulate(name, backend, shots):
    circuit, digest = load(name)
    kinds = ["basis", "interfere"]
    if name in ("asin", "atan"):
        kinds.append("injected_z")
    runs = {}
    for kind in kinds:
        body, expected = experiment(circuit, CASES[name], kind)
        result = backend.run(body, shots=shots, seed_simulator=37601).result()
        require(result.success, str(result.status))
        counts = result.get_counts(0)
        check_readout(counts, circuit.num_qubits, circuit.num_clbits, shots, expected)
        runs[kind] = {"expected": hex(expected), "shots": shots}
        print(name, kind, shots, "passed", file=sys.stderr, flush=True)
    return dict(qasm_sha256=digest, qubits=circuit.num_qubits, runs=runs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", action="append", choices=CASES)
    args = parser.parse_args()
    from qiskit_aer import AerSimulator

    backend = AerSimulator(
        method="matrix_product_state",
        precision="double",
        matrix_product_state_truncation_threshold=1e-16,
        max_parallel_threads=2,
        max_parallel_shots=1,
        fusion_enable=False,
    )
    reports = {
        name: simulate(name, backend, 8 if CASES[name][0] == 6 else 2)
        for name in args.program or CASES
    }
    versions = {
        name: version(name) for name in ("qiskit", "qiskit-aer", "qiskit-qasm3-import")
    }
    print(json.dumps(dict(versions=versions, programs=reports), sort_keys=True))


if __name__ == "__main__":
    main()
