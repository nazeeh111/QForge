"""Cross-check arithmetic and verifier boundaries independently of large jobs."""

import json
import math
import random
import unittest
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge import check, linear, widecheck
from qforge.compiler import compile_to
from qforge.k25 import checker

ROOT = Path(__file__).resolve().parents[1]


def pack(vals, k):
    return [sum(((x >> j) & 1) << i for i, x in enumerate(vals)) for j in range(k)]


def independent_replay(k, ir, x, b, z):
    # Whole-program basis columns. No stages, lookup guards or arithmetic
    # hypotheses beyond the public wire order.
    ones = (1 << len(x)) - 1
    q = pack(b, k) + pack(x, k) + [0] * (ir["qubits"] - 2 * k)
    want = q.copy()
    want[:k] = pack([a + c for a, c in zip(b, z)], k)
    sign = 0
    for g, *ix in ir["ops"]:
        t = ix[-1]
        if g == "x":
            q[t] ^= ones
        elif g == "cx":
            q[t] ^= q[ix[0]]
        else:
            ab = q[ix[0]] & q[ix[1]]
            if g == "and" and q[t] or g == "unand" and q[t] != ab:
                return False
            if g == "r0":
                sign ^= ab & q[t]
            q[t] ^= ab
            if g == "r1":
                sign ^= ab & q[t]
    return sign == 0 and q == want


class Segments(unittest.TestCase):
    def setUp(self):
        self.example = check.load(ROOT / "examples/atan25.json")
        self.s = self.example | dict(bits=11, workspace=22, tolerance="1/512")

    def test_every_layout(self):
        k, d, p, g = 11, 6, 3, 7
        xs = list(range(-512, 513))
        bs = [((i * 1759) ^ 794) & 2047 for i in xs]
        for folded in (True, False):
            co = linear.coefficients(k, d, p, g, folded)
            radius, _ = widecheck.numerical(k, d, p, g, co, folded)
            self.assertLessEqual(radius, Fraction(1, 512))

            def value(x):
                u = abs(x) if folded else (x % 2048)
                c, m = co[u >> d]
                raw = (check.signed(c, k + p) * (1 << (g - p)) + m * (u % 64)) // (1 << g)
                return -raw if x < 0 and folded else raw

            zs = [value(x) for x in xs]
            self.assertLessEqual(
                max(abs(math.atan(x / 512) - z / 512) for x, z in zip(xs, zs)), float(radius)
            )
            for split, residual, space in [
                (True, False, 22),
                (False, True, 22),
                (False, False, 27),
            ]:
                for recoded in (True, False) if split or residual else (False,):
                    for model in ("unitary", "adaptive"):
                        plan = (d, p, g, split, space, residual, folded, recoded)
                        s = self.s | dict(model=model, workspace=space)
                        cert = dict(
                            offset_bits=d,
                            intercept_bits=p,
                            guard_bits=g,
                            coefficients=co,
                            split=split,
                            residual=residual,
                            folded=folded,
                            recoded=recoded,
                        )
                        with self.subTest(plan=plan, model=model):
                            ir = json.loads(check.canonical(linear.schedule(s, co, plan)))
                            self.assertTrue(independent_replay(k, ir, xs, bs, zs))
                            self.assertGreater(widecheck.verify_program(s, ir, cert)[0], 0)

    def test_new_bundle_and_rehashed_changes(self):
        with TemporaryDirectory(ignore_cleanup_errors=True) as t:
            root = Path(t) / "atan"
            result = compile_to(self.s, root)
            self.assertEqual(result["columns"], 2**22)
            self.assertEqual(result["synthesis_error"], 0)
            self.assertEqual(result["valid_inputs"], 1025)
            cert = check.load(root / "certificate.json")
            ir = check.load(root / "circuit.json")

            def test_change(ir, why, edits=None):
                data = check.canonical(ir)
                (root / "circuit.json").write_bytes(data)
                c = cert | dict(circuit_sha256=sha256(data).hexdigest()) | (edits or {})
                (root / "certificate.json").write_bytes(check.canonical(c))
                with self.assertRaisesRegex(check.Rejected, why):
                    check.check(root, self.s)

            self.assertTrue(cert["folded"] and cert["recoded"])
            first = ir["ops"][0]
            ir["ops"][0] = ["x", 0]
            test_change(ir, "reflection")
            ir["ops"][0] = first
            test_change(ir, "stage count", dict(recoded=False))
            corrupted = [list(r) for r in cert["coefficients"]]
            corrupted[1][0] = 1232
            test_change(ir, "segment bound", dict(coefficients=corrupted))
            test_change(ir, "cost", dict(resources=cert["resources"] | {"logical_qubits": False}))
            # Change a relative phase while preserving the classical action.
            j = next(i for i, op in enumerate(ir["ops"]) if op[0] == "r0")
            ir["ops"][j][0] = "r1"
            test_change(ir, "phase")

    def test_protected_25(self):
        directory = ROOT / "certificates/atan25"
        got = check.check(directory, self.example, error_only=True)
        self.assertEqual(got["valid_inputs"], 16777217)
        self.assertLess(Fraction(got["error_bound"]), Fraction(1, 8000000))
        with self.assertRaisesRegex(ValueError, "specification"):
            check.check(directory, self.example | dict(budget=47), error_only=True)
        with self.assertRaisesRegex(ValueError, "no certified"):
            linear.search(self.example | dict(workspace=1))
        s = check.load(ROOT / "examples/asin25.json")
        checker.specification(s | dict(domain=[-1, 1]))
        widecheck.specification(self.s | dict(domain=["-2/2", "1.0"]))
        with self.assertRaises(check.Rejected):
            widecheck.specification(self.s | dict(domain=[-1, True]))
        for edits in [
            dict(bits=24),
            dict(workspace=49),
            dict(model="unitary"),
            dict(tolerance="1/8000001"),
        ]:
            with self.assertRaises(check.Rejected):
                checker.specification(s | edits)

    def test_random_decision_diagram(self):
        rng = random.Random(941)
        b = widecheck.BDD()
        full = (1 << 256) - 1
        values = [(0, 0), (1, full)] + [
            (b.node(i, 0, 1), check.bitplane(i, full)) for i in range(8)
        ]
        for j in range(1200):
            (x, a), (y, c) = rng.sample(values, 2)
            values.append((b.both(x, y), a & c) if j % 2 else (b.xor(x, y), a ^ c))
        self.assertEqual(len(set(values)), len({a for _, a in values}))
        self.assertEqual(len(set(values)), len({x for x, _ in values}))


if __name__ == "__main__":
    unittest.main()
