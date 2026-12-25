# Copyright 2026 Nazeeh Abdul-Hadi
#
# SPDX-License-Identifier: MIT

"""Load and verify compiled fixed-point arctangent and arcsine circuits in Qiskit.

Compiles two 6-bit QForge examples (unitary arctangent and adaptive arcsine with
mid-circuit measurement and classical feedforward), verifies each certificate with
qforge-check, loads the OpenQASM 3 export unchanged via qiskit.qasm3.loads, and
simulates all 64 inputs in one uniform-superposition run on Aer. Every basis state
is checked against certificate.json with clean ancillas.

Requirements (tested with Python 3.13):
    pip install git+https://github.com/nazeeh111/QForge.git qiskit==2.6.3 qiskit-aer==0.18.4 qiskit-qasm3-import==0.6.0

Run from anywhere:
    python qiskit_atan_asin_demo.py
"""

import json
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from importlib.metadata import version
from pathlib import Path

import numpy as np
from qiskit import QuantumCircuit, qasm3
from qiskit_aer import AerSimulator

SPECS = {
    "atan": {
        "function": "atan",
        "domain": ["-1", "1"],
        "bits": 6,
        "tolerance": "3/64",
        "workspace": 10,
        "model": "unitary",
        "budget": 48,
        "objective": "t",
    },
    "asin": {
        "function": "asin",
        "domain": ["-1", "1"],
        "bits": 6,
        "tolerance": "3/64",
        "workspace": 10,
        "model": "adaptive",
        "budget": 48,
        "objective": "t",
    },
}

TARGETS = {"atan": np.arctan, "asin": np.arcsin}
SAMPLES = [48, 56, 60, 0, 4, 8, 16]

scripts = Path(sys.executable).parent
work = Path(tempfile.mkdtemp(prefix="qforge_qiskit_"))
simulator = AerSimulator(method="statevector")

print("qiskit", version("qiskit"), "| qiskit-aer", version("qiskit-aer"),
      "| qiskit-qasm3-import", version("qiskit-qasm3-import"))

failures = 0
for name, spec in SPECS.items():
    k = spec["bits"]
    scale = 2 ** (k - 2)
    spec_path = work / f"{name}.json"
    spec_path.write_text(json.dumps(spec, indent=2) + "\n")
    build = work / name

    subprocess.run(
        [str(scripts / "qforge"), "compile", str(spec_path), "-o", str(build)],
        check=True, capture_output=True, text=True,
    )
    checked = subprocess.run(
        [str(scripts / "qforge-check"), str(spec_path), str(build)],
        check=True, capture_output=True, text=True,
    )
    report = json.loads(checked.stdout)
    bound = Fraction(report["error_bound"])

    print()
    print(f"{name}: {k}-bit {spec['model']} export, tolerance {spec['tolerance']}")
    print(f"  certified error bound: {report['error_bound']} = {float(bound):.6f}")

    # Qiskit supports include "stdgates.inc"; so load circuit.qasm unchanged.
    circuit = qasm3.loads((build / "circuit.qasm").read_text())
    counts = Counter(inst.operation.name for inst in circuit.data)
    n = circuit.num_qubits
    print(f"  loaded {len(circuit.data)} instructions on {n} qubits, "
          f"{circuit.num_clbits} classical bit{'s' if circuit.num_clbits != 1 else ''}")
    print(f"  measurements: {counts['measure']}, conditional gates: {counts['if_else']}")

    table = json.loads((build / "certificate.json").read_text())["table"]

    run = QuantumCircuit(n, circuit.num_clbits)
    for i in range(k):
        run.h(k + i)
    run.compose(circuit, inplace=True)
    run.save_statevector()
    state = np.asarray(simulator.run(run, shots=1).result().get_statevector())
    probs = np.abs(state) ** 2

    support = np.nonzero(probs > 1e-12)[0]
    results = {}
    matches = 0
    worst = 0.0
    for index in support:
        index = int(index)
        x_word = (index >> k) & ((1 << k) - 1)
        out_word = index & ((1 << k) - 1)
        clean = (index >> (2 * k)) == 0
        even = abs(probs[index] - 1 / 2**k) < 1e-9
        matches += out_word == table[x_word] and clean and even
        results[x_word] = out_word

    print(f"  basis states with nonzero probability: {len(support)}")
    print(f"  inputs matching the certificate table: {matches} of {len(table)}")
    if matches != len(table) or len(support) != len(table):
        failures += 1

    def signed(word):
        return word - 2**k if word >= 2 ** (k - 1) else word

    print("       x   increment   target     abs error")
    for x_word in SAMPLES:
        x_value = signed(x_word) / scale
        increment = signed(results[x_word]) / scale
        target = float(TARGETS[name](x_value))
        error = abs(increment - target)
        worst = max(worst, error)
        print(f"  {x_value:6.3f}   {increment:9.4f}   {target:7.4f}   {error:9.6f}")
    print(f"  largest sample error {worst:.6f}, certified bound {float(bound):.6f}")
    if worst > float(bound) + 1e-12:
        failures += 1

print()
if failures:
    print(f"FAILED: {failures} checks did not match")
    sys.exit(1)
print("Both exports match their certificate tables on all 64 inputs.")
