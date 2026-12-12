"""Acceptance and fault-injection tests independent of third-party simulators."""

import json
import subprocess
import sys
import unittest
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge import check, lower
from qforge.circuit import borrowed_mcx, carry_tree, mobius, ripple
from qforge.compiler import Exhausted, compile_to, search
from qforge.lean import source

ROOT = Path(__file__).resolve().parents[1]


class Oracles(unittest.TestCase):
    def setUp(self):
        self.s = check.load(ROOT / "examples/atan.json")
        self.dir = TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(self.dir.cleanup)
        self.tmp = Path(self.dir.name)

    def test_examples_regenerate(self):
        for name in ("atan", "asin"):
            spec = check.load(ROOT / f"examples/{name}.json")
            directory = ROOT / f"certificates/{name}"
            result = check.check(directory, spec)
            self.assertEqual(result["columns"], 4096)
            self.assertEqual(result["valid_inputs"], 33)
            self.assertLessEqual(Fraction(result["error_bound"]), Fraction(3, 64))
            for file, content in search(spec).items():
                self.assertEqual((directory / file).read_bytes(), content, file)
            self.assertEqual(
                source(spec, directory),
                (ROOT / f"proofs/QForge/{name.capitalize()}.lean").read_text(),
            )

    def test_standalone(self):
        where = self.tmp / "bundle"
        compile_to(self.s, where)
        result = subprocess.run(
            [
                sys.executable,
                "-I",
                "-S",
                str(ROOT / "qforge/check.py"),
                str(ROOT / "examples/atan.json"),
                str(where),
            ],
            cwd=self.tmp,
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertEqual(json.loads(result.stdout)["columns"], 4096)
        with self.assertRaisesRegex(ValueError, "exists"):
            compile_to(self.s, where)

    def test_analytic_and_exact_families(self):
        for f in ("atan", "asin", "sin", "cos", "sqrt", "poly"):
            s = self.s | dict(bits=4, budget=8, tolerance="1/8", function=f)
            if f == "sqrt":
                s["domain"] = ["0", "1"]
            if f == "poly":
                s["coefficients"] = ["1/4", "1/2", "-1/4"]
            got = compile_to(s, self.tmp / f)
            self.assertEqual(got["synthesis_error"], 0)
            self.assertEqual(got["columns"], 256)
        s = self.s | dict(bits=4, domain=["-1/10", "1/10"], budget=4, tolerance=0, workspace=0)
        self.assertEqual(compile_to(s, self.tmp / "zero")["resources"]["gates"], 0)

    def test_stress(self):
        with self.assertRaises(Exhausted):
            search(self.s | dict(bits=4, tolerance=0, budget=4))
        with self.assertRaises(Exhausted):
            search(self.s | dict(workspace=0, budget=5))
        one = self.s | dict(bits=4, tolerance="1/8", workspace=1, budget=1)
        self.assertEqual(compile_to(one, self.tmp / "one")["resources"]["logical_qubits"], 9)

    def test_mobius(self):
        for k in range(1, 9):
            w = [(i * 41 + i * i) % (1 << k) for i in range(1 << k)]
            self.assertEqual(mobius(mobius(w)), w)

    def test_borrowed_controls(self):
        for m in range(3, 8):
            gates = borrowed_mcx(list(range(m)), m, m + 2)
            for word in range(1 << (m + 2)):
                now = word
                for _, a, b, t in gates:
                    now ^= ((now >> a) & (now >> b) & 1) << t
                self.assertEqual(now, word ^ ((1 << m) if word % (1 << m) == (1 << m) - 1 else 0))

    def test_adders(self):
        for k in (3, 4, 5):
            a, b = list(range(k, 2 * k - 1)), list(range(k))
            tmp = list(range(2 * k, 3 * k - 1))
            for gates in [
                ripple(a, b, tmp[0]),
                carry_tree(a, b, tmp, "unitary"),
                carry_tree(a, b, tmp, "adaptive"),
            ]:
                ops = [list(g) for g in gates + [("cx", 2 * k - 1, k - 1)]]
                check.verify_map(k, 3 * k - 1, ops, list(range(1 << k)), "adaptive")
                self.assertEqual(
                    check.parse_assembly(lower.qasm(3 * k - 1, ops), 3 * k - 1, ops),
                    lower.count(3 * k - 1, ops),
                )

    def test_schema(self):
        for mod in [
            dict(bits=True),
            dict(bits=25),
            dict(function="eval"),
            dict(workspace=-1),
            dict(tolerance="1e-999999"),
            dict(tolerance=-1),
            dict(domain=["-2", "1"]),
            dict(domain=["1/101", "1/97"]),
            dict(unrequested=1),
            dict(model="noise"),
        ]:
            with self.assertRaises(check.Rejected):
                check.specification(self.s | mod)
        f = self.tmp / "dupes.json"
        f.write_text('{"a":1,"a":2}')
        with self.assertRaises(check.Rejected):
            check.load(f)

    def test_accumulator_and_sign_faults(self):
        # All zero accumulators would miss an input-conditional relative phase
        # from two R0 gates. Their unsigned permutation is the identity.
        with self.assertRaisesRegex(check.Rejected, "sign"):
            check.verify_map(3, 6, [["r0", 3, 0, 1]] * 2, [0] * 8, "unitary")
        with self.assertRaisesRegex(check.Rejected, "output"):
            check.verify_map(3, 6, [["cx", 0, 2]], [0] * 8, "unitary")
        with self.assertRaisesRegex(check.Rejected, "workspace"):
            check.verify_map(3, 7, [["cx", 3, 6]], [0] * 8, "unitary")
        with self.assertRaisesRegex(check.Rejected, "measurement"):
            check.verify_map(3, 7, [["unand", 3, 4, 6]], [0] * 8, "adaptive")
        with self.assertRaisesRegex(check.Rejected, "aliased"):
            check.verify_map(3, 7, [["cx", 0, 0]], [0] * 8, "adaptive")

    def test_tamper_after_rehash(self):
        for name in ("asin", "atan"):
            folder = ROOT / "certificates" / name
            spec = check.load(ROOT / f"examples/{name}.json")
            cert = check.load(folder / "certificate.json")
            ir = check.load(folder / "circuit.json")
            text = (folder / "circuit.qasm").read_text()

            def reject(c=cert, program=ir, asm=text, expected=spec):
                changed = deepcopy(c)
                changed["qasm_sha256"] = sha256(asm.encode()).hexdigest()
                changed["circuit_sha256"] = check.digest(program)
                for file, data in [("spec", spec), ("certificate", changed), ("circuit", program)]:
                    (self.tmp / (file + ".json")).write_bytes(check.canonical(data))
                (self.tmp / "circuit.qasm").write_text(asm)
                with self.assertRaises(check.Rejected):
                    check.check(self.tmp, expected)

            reject(expected=spec | dict(tolerance="1/8"))
            reject(cert | {"error_bound": "0"})
            reject(cert | {"table": [0] * 64})
            reject(cert | {"synthesis_error": 1})
            reject(cert | {"resources": cert["resources"] | {"depth": 0}})
            reject(program=ir | {"qubits": 1000})
            reject(program=ir | {"ops": ir["ops"] + [["x", 0]]})
            reject(asm=text + "x q[1];\n")
            reject(asm=text.replace("tdg q", "t q", 1))
            if name == "asin":
                reject(asm=text.replace("if (m == 1)", "if (m == 0)", 1))
                reject(asm=text.replace("m[0] = measure", "m = measure", 1))

    def test_every_expansion(self):
        for macro in ("ccx", "r0", "r1", "and", "unand"):
            check.exact_block(macro, lower.expand((macro, 0, 1, 2)))
        with self.assertRaises(check.Rejected):
            check.exact_block("r0", lower.expand(("r1", 0, 1, 2)))
        with self.assertRaises(check.Rejected):
            check.exact_block("unand", (("h", 2), ("measure", 2), ("if_x", 2)))


if __name__ == "__main__":
    unittest.main()
