"""Optional checks of the third-party reader, exercised by the wheel workflow."""

import unittest
from hashlib import sha256
from importlib.util import find_spec
from pathlib import Path
from tempfile import TemporaryDirectory

if find_spec("qiskit_qasm3_import"):
    from scripts.qasm import inspect, parse, reconstruct

PROGRAM = """OPENQASM 3.0;
include "stdgates.inc";
qubit[6] q;
bit[1] m;
// 0
t q[4];
cx q[4], q[1];
// 1 1
h q[2];
m[0] = measure q[2];
if (m == 1) { cx q[4], q[1]; }
if (m == 1) { x q[2]; }
tdg q[2];
"""


@unittest.skipUnless(find_spec("qiskit_qasm3_import"), "optional OpenQASM importer")
class ExternalParser(unittest.TestCase):
    def test_order_and_controls(self):
        for old, new in [
            ("\ncx q[4], q[1];", "\ncx q[1], q[4];"),
            ("{ cx q[4], q[1];", "{ cx q[1], q[4];"),
            ("measure q[2]", "measure q[0]"),
            ("m == 1", "m == 0"),
            ("t q[4];\ncx q[4], q[1];", "cx q[4], q[1];\nt q[4];"),
        ]:
            with self.subTest(old=old):
                other = parse(PROGRAM.replace(old, new, 1))
                with self.assertRaisesRegex(ValueError, "operand mismatch|unknown conditional"):
                    reconstruct(other, PROGRAM)

    def test_branch_phase(self):
        circuit = parse(PROGRAM)
        circuit.data[4].operation.blocks[0].global_phase = 1
        with self.assertRaisesRegex(ValueError, "conditional body"):
            reconstruct(circuit, PROGRAM)

    def test_shared_classical_clock(self):
        cost = dict(
            logical_qubits=6,
            t=2,
            gates=7,
            depth=5,
            t_depth=2,
            measurements=1,
            feedforward=2,
            counts=dict(t=1, cx=1, h=1, measure=1, if_cx=1, if_x=1, tdg=1),
            qasm_sha256=sha256(PROGRAM.encode()).hexdigest(),
        )
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / "test.qasm"
            file.write_text(PROGRAM, encoding="ascii")
            self.assertEqual(inspect(file, cost)["depth"], 5)
            for key in ("t_depth", "depth", "feedforward", "qasm_sha256"):
                with self.subTest(key=key), self.assertRaises(ValueError):
                    inspect(file, {**cost, key: 0})


if __name__ == "__main__":
    unittest.main()
