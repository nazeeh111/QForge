"""Optional tests of the readout and interference harness."""

import unittest
from importlib.util import find_spec

if find_spec("qiskit_qasm3_import"):
    from qiskit.quantum_info import Statevector

    from scripts.backend_probe import (
        CASES,
        check_readout,
        experiment,
        load,
        prepare,
        word,
    )


@unittest.skipUnless(find_spec("qiskit_qasm3_import"), "optional OpenQASM importer")
class Probe(unittest.TestCase):
    def test_interference_negative_control(self):
        # Exhaust the ordered 3-bit pairs and check phase as well as support.
        for u in range(8):
            for v in range(8):
                if u == v:
                    continue
                c = prepare(3, u, v)
                psi = Statevector.from_instruction(c)
                self.assertAlmostEqual(abs(psi[u]) ** 2, 0.5)
                self.assertAlmostEqual(abs(psi[v] - 1j * psi[u]), 0.0)
                self.assertAlmostEqual(abs(psi.evolve(c.inverse())[0]), 1.0)
                bit = (u ^ v) & -(u ^ v)
                inv = c.inverse()
                c.z(bit.bit_length() - 1)
                wrong = Statevector.from_instruction(c.compose(inv))
                self.assertAlmostEqual(abs(wrong[bit]), 1.0)

    def test_read_every_bit(self):
        check_readout({"0001 0": 2, "0001 1": 3}, 4, 1, 5, 1)
        check_readout({"0001": 3}, 4, 0, 3, 1)
        for counts in ({"1001 1": 3}, {"0001": 3}, {"0001 1": 2}, {"001 1": 3}):
            with self.assertRaises(ValueError):
                check_readout(counts, 4, 1, 3, 1)

    def test_program_slice(self):
        for name in ("asin", "atan"):
            qc, _ = load(name)
            k, scale, _, _, half = CASES[name]
            for kind in ("basis", "interfere", "injected_z"):
                body, expected = experiment(qc, CASES[name], kind)
                self.assertEqual(qc.num_qubits, body.num_qubits)
                self.assertEqual(body.num_clbits, qc.num_clbits + qc.num_qubits)
                self.assertEqual(body.cregs[-1].name, "out")
                if kind == "basis":
                    self.assertEqual(expected, word(k, scale // 2, half - 1))
                elif kind == "interfere":
                    self.assertEqual(expected, 0)
                else:
                    self.assertEqual(expected.bit_count(), 1)
