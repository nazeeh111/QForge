import random
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge import check
from qforge.check import Rejected
from qforge.k25 import checker
from qforge.k25.export import factor_affine, factor_visits, hg, quadratic, route, visits
from qforge.k25.grid import bracket
from qforge.k25.replay import planes, run
from qforge.k25.verify_export import gadget, match, signature
from reference.audit import NAMES, reports


class Reference(unittest.TestCase):
    def test_padded_comparison(self):
        root = Path(__file__).resolve().parents[1]
        source = root / "certificates/asin25"
        with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            out = Path(tmp)
            for name in ("grid.txt", "spec.json", "ops.jsonl"):
                (out / name).write_bytes((source / name).read_bytes())
            data = (source / "baseline.qasm").read_bytes()
            self.assertEqual(sha256(data).hexdigest(), checker.BASELINE)
            lines = data.splitlines(keepends=True)
            lines.insert(5, b"x q[0];\nx q[0];\n")
            padded = b"".join(lines)
            (out / "baseline.qasm").write_bytes(padded)
            cert = check.load(source / "certificate.json")
            cert["baseline"]["qasm_sha256"] = sha256(padded).hexdigest()
            cert["baseline"]["gates"] += 2
            (out / "certificate.json").write_bytes(check.canonical(cert))
            with self.assertRaisesRegex(Rejected, "literal baseline changed"):
                check.check(out, check.load(source / "spec.json"))

    def test_audit_names(self):
        rows = [f"'{n}' depends on axioms: [propext]" for n in sorted(NAMES)]
        text = "\n".join(rows)
        self.assertEqual(set(reports(text)), NAMES)
        for candidate in (
            text + "\n" + rows[0],
            text.replace("QuantumComputation.Specs.", "Other."),
            text.replace("propext", "sorryAx"),
            "\n".join(rows[1:]),
        ):
            with self.assertRaises(ValueError):
                reports(candidate)

    def test_affine_rectangles(self):
        rng = random.Random(37)
        for _ in range(30):
            block = []
            for i in range(100):
                a, b = rng.sample(range(12), 2)
                op = rng.choice(("cx", "cx", "cx", "x", "cz", "z"))
                block.append((op, a, b) if op in ("cx", "cz") else (op, a))
            self.assertEqual(signature(block), signature(factor_affine(block)))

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
        gadget(op, factor_visits(raw))
        with self.assertRaises(Rejected):
            gadget(op, raw[:1] + [("tdg", 3)] + raw[2:])


if __name__ == "__main__":
    unittest.main()
