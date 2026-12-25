# Copyright 2026 Nazeeh Abdul-Hadi
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

r"""
Load a compiled fixed-point arctangent circuit in PennyLane
===========================================================

External circuit compilers usually hand you a QASM file and a claimed error bound. This how-to
compiles a 6-bit fixed-point arctangent circuit with
`QForge <https://github.com/nazeeh111/QForge>`__ [#qforge]_, loads the OpenQASM 3 export into
PennyLane via :func:`pennylane.from_qasm3`, and checks every basis state against its certificate
table.

QForge synthesizes signed fixed-point add oracles: given a target function, domain, word width,
and error tolerance, it emits a reversible circuit for
:math:`|b, x, 0\rangle \rightarrow |b + z(x) \bmod 2^k, x, 0\rangle`, where :math:`z(x)` is the
signed increment approximating :math:`\arctan(x)` on the fixed-point grid. Alongside the circuit,
it writes a certificate that ``qforge-check`` verifies independently without rerunning synthesis.

Compile and check the circuit
-----------------------------

Here we compile :math:`\arctan(x)` on :math:`[-1, 1]` with 6-bit words and a tolerance of
:math:`3/64`. Selecting the ``unitary`` model keeps the output free of mid-circuit measurements
and classical feedforward, which PennyLane 0.45 requires for OpenQASM 3 import. The JSON spec
matches ``examples/atan.json`` in QForge and is written to a temporary directory so this script
runs standalone.
"""

import json
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
import pennylane as qp

work = Path(tempfile.mkdtemp(prefix="qforge_demo_"))
spec = {
    "function": "atan",
    "domain": ["-1", "1"],
    "bits": 6,
    "tolerance": "3/64",
    "workspace": 10,
    "model": "unitary",
    "budget": 48,
    "objective": "t",
}
spec_path = work / "atan.json"
spec_path.write_text(json.dumps(spec, indent=2) + "\n")
build = work / "atan"

scripts = Path(sys.executable).parent  # console scripts installed next to this Python

subprocess.run(
    [str(scripts / "qforge"), "compile", str(spec_path), "-o", str(build)],
    check=True,
    capture_output=True,
    text=True,
)
checked = subprocess.run(
    [str(scripts / "qforge-check"), str(spec_path), str(build)],
    check=True,
    capture_output=True,
    text=True,
)
report = json.loads(checked.stdout)

######################################################################
# ``qforge-check`` verifies the compiled circuit against the original spec and returns a JSON
# report. The certified error bound is an exact rational number covering the signed increment
# before modular addition into the accumulator.

bound = Fraction(report["error_bound"])
print(f"valid inputs checked: {report['valid_inputs']}")
print(f"certified error bound: {report['error_bound']} = {float(bound):.6f}")
print(f"requested tolerance:   {spec['tolerance']} = {float(Fraction(spec['tolerance'])):.6f}")
print(f"logical qubits: {report['resources']['logical_qubits']}")
print(f"measurements: {report['resources']['measurements']}")

######################################################################
# Import the circuit into PennyLane
# ---------------------------------
#
# :func:`pennylane.from_qasm3` in PennyLane 0.45 does not support the ``include "stdgates.inc";``
# header line, so we strip that single line and pass the remaining gate body unchanged.

qasm_lines = (build / "circuit.qasm").read_text().splitlines()
print("removed:", [line for line in qasm_lines if line.strip().startswith("include")])
qasm = "\n".join(line for line in qasm_lines if line.strip() != 'include "stdgates.inc";') + "\n"

imported = qp.from_qasm3(qasm)
tape = qp.tape.make_qscript(imported)()
counts = Counter(op.name for op in tape.operations)

expected = ["CNOT", "Hadamard", "T", "Adjoint(T)", "S", "Adjoint(S)"]
print(f"operations: {len(tape.operations)}")
print(f"wires: {len(tape.wires)}")
for name in expected:
    print(f"  {name}: {counts[name]}")
print(f"other operations: {sum(counts.values()) - sum(counts[n] for n in expected)}")

######################################################################
# PennyLane builds 687 operations on 20 wires (``q[0]`` through ``q[19]``), matching the gate
# counts in the certificate.
#
# Verify all 64 basis states in one run
# -------------------------------------
#
# Wires ``q[0]`` through ``q[k-1]`` hold the accumulator :math:`b` (least-significant bit first),
# wires ``q[k]`` through ``q[2k-1]`` hold the input :math:`x`, and the remaining wires are
# ancillas that start and must end at zero. Both registers use 6-bit two's complement with scale
# :math:`2^{k-2} = 16`.
#
# Putting the input register into a uniform superposition over all 64 6-bit words lets a single
# execution on ``lightning.qubit`` check every input at once. Each input :math:`x` should appear
# paired with accumulator value ``table[x]`` from ``certificate.json``, with clean ancillas and
# probability :math:`1/64`.

k = spec["bits"]
scale = 2 ** (k - 2)
table = json.loads((build / "certificate.json").read_text())["table"]
wires = [f"q[{i}]" for i in range(20)]
dev = qp.device("lightning.qubit", wires=wires)


def signed(word):
    return word - 2**k if word >= 2 ** (k - 1) else word


@qp.qnode(dev)
def run_all_inputs():
    for i in range(k):
        qp.Hadamard(f"q[{k + i}]")
    imported()
    return qp.probs(wires=wires)


probs = run_all_inputs()
support = np.nonzero(probs > 1e-12)[0]
results = {}
matches = 0
for index in support:
    bits = [(int(index) >> (19 - j)) & 1 for j in range(20)]
    x_word = sum(bits[k + i] << i for i in range(k))
    out_word = sum(bits[i] << i for i in range(k))
    clean = not any(bits[2 * k :])
    even = abs(float(probs[index]) - 1 / 64) < 1e-9
    matches += out_word == table[x_word] and clean and even
    results[x_word] = out_word

print(f"basis states with nonzero probability: {len(support)}")
print(f"inputs matching the certificate table: {matches} of {len(table)}")

######################################################################
# Finally, decode seven sample inputs across :math:`[-1, 1]` and compare the circuit's increment
# directly against :math:`\arctan(x)`.

print("     x   x word   increment   atan(x)   abs error")
for x_word in [48, 56, 60, 0, 4, 8, 16]:
    x_value = signed(x_word) / scale
    increment = signed(results[x_word]) / scale
    target = np.arctan(x_value)
    print(
        f"{x_value:6.3f}   {x_word:6d}   {increment:9.4f}   {target:7.4f}   {abs(increment - target):9.6f}"
    )

######################################################################
# All 64 basis states match the certificate table with clean ancillas, and every decoded sample
# stays within the certified bound (``43746649715/1099511627776``, about 0.0398), well under the
# requested ``3/64`` (0.046875) tolerance.
#
# Supported exports
# -----------------
#
# This import path applies to unitary QForge exports only. Exports that rely on mid-circuit
# measurement and classical feedforward (such as QForge's 6-bit ``asin`` circuit) stop at the
# first conditional instruction in PennyLane 0.45.1 even after stripping the include line. The
# 25-bit ``atan`` export was not tested here.
#
# References
# ----------
#
# .. [#qforge]
#
#     Nazeeh Abdul-Hadi,
#     "QForge: checkable synthesis of signed fixed-point quantum add oracles,"
#     `QForge repository <https://github.com/nazeeh111/QForge>`__, 2026.
