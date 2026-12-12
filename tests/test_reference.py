import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reference"))
from export import hg, quadratic, route, visits
from grid import bracket
from replay import planes, run
from verify_export import gadget, match, signature

from qforge.check import Rejected


class Reference(unittest.TestCase):
    def test_pi(self):
        bracket()

    def test_transpose(self):
        data = [i * i % 2**25 for i in range(136)]
        actual = list(planes(b"".join(j.to_bytes(4, "little") for j in data)))
        self.assertEqual(
            actual, [sum(((x >> j) & 1) << i for i, x in enumerate(data)) for j in range(25)]
        )

    def test_guards_and_sign(self):
        q = [0] * 100
        q[25] = 1
        with self.assertRaisesRegex(ValueError, "phase"):
            run([["z", 25]], q, 1)
        with self.assertRaisesRegex(ValueError, "guard"):
            run([["unand", 25, 25, 51]], q, 1)

    def test_quadratic(self):
        rng = random.Random(7)
        for k in range(3, 16):
            edges = [(i, j) for i in range(k) for j in range(i) if rng.random() < 0.65]
            lin = [j for j in range(k) if rng.random() < 0.6]
            naive = [("cz", *edge) for edge in edges] + [("z", u) for u in lin]
            opt = quadratic(edges, lin)
            self.assertEqual(signature(opt), signature(naive))
            self.assertLessEqual(len(opt), len(naive))
            self.assertNotEqual(signature(opt + [("z", 0)]), signature(naive))

    def test_effective_uncompute(self):
        block = [["unquad", [[0, 1]], [2], 3]]
        wanted = [("h", 3), ("measure", 3), ("if_cz", 0, 1), ("if_z", 2), ("if_x", 3)]
        match(block, wanted)
        with self.assertRaises(Rejected):
            match(block, wanted[:-2] + wanted[-1:])

    def test_parity_phase(self):
        op = ["hg", 3, [[False, []], [False, [1]]], [[False, [0]], [False, [1]]], False, [0]]
        raw = hg(op)
        gadget(op, raw)
        gadget(op, hg(op, route(visits(op))))
        with self.assertRaises(Rejected):
            gadget(op, raw[:1] + [("tdg", 3)] + raw[2:])


if __name__ == "__main__":
    unittest.main()
