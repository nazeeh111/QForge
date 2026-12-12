"""Check the independent expansion, predicate preservation and cost pins."""

import json
import unittest

from scripts.check_dynamic import (
    BASE,
    ROOT,
    artifacts,
    audit,
    body,
    expansion,
    interleaved,
    require_equal,
    validate_cost,
)


class Dynamic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.examples = artifacts()
        cls.certificate = (BASE / "certificate.json").read_bytes()
        cls.ablation = (ROOT / "results/asin_ablation.json").read_bytes()

    def test_canonical_charges(self):
        for (_, record), (count, dependent, depth, t_depth) in zip(
            self.examples,
            [
                (130716, 82102, 114477, 3042),
                (125435, 82102, 108311, 3036),
                (95883, 52550, 78983, 3036),
            ],
            strict=True,
        ):
            c = record["expanded"]
            self.assertEqual(
                (c["gates"], c["feedforward"], c["depth"], c["t_depth"]),
                (count, dependent, depth, t_depth),
            )
            self.assertEqual(
                (c["t"], c["measurements"], c["logical_qubits"]), (3698, 834, 100)
            )

    def test_untrusted_cost_record(self):
        for key in ["baseline", "resources"]:
            for field in [
                "gates",
                "measurements",
                "feedforward",
                "t",
                "t_depth",
                "depth",
            ]:
                cert = json.loads(self.certificate)
                cert[key][field] += 1
                with self.assertRaisesRegex(ValueError, "arcsine certificate"):
                    validate_cost(
                        json.dumps(cert).encode(), self.ablation, self.examples
                    )
        raw = self.ablation.replace(b"52841", b"52842", 1)
        self.assertNotEqual(raw, self.ablation)
        with self.assertRaisesRegex(ValueError, "unreviewed ablation"):
            validate_cost(self.certificate, raw, self.examples)

    def test_upstream_order_guard_and_phase(self):
        ops, _ = self.examples[0]
        stream = body(g for op in ops for g in expansion(op))
        raw = (BASE / "baseline.qasm").read_bytes()
        for old, new in [(b"if (m == 1)", b"if (m == 0)"), (b"z q[", b"s q[")]:
            self.assertIn(old, stream)
            with self.assertRaisesRegex(ValueError, "upstream primitive sequence"):
                audit(raw, "literal", stream.replace(old, new, 1))

    def test_guarded_operands(self):
        cmd = ("cz", 40, 45, True)
        out = interleaved([cmd])
        self.assertEqual(out.splitlines()[0], b"@if (m == 1) { cz q[40], q[45]; }")
        self.assertEqual(out.count(b"if (m == 1)"), 7)
        self.assertEqual(out.count(b"cx q[40], q[45]"), 2)
        with self.assertRaisesRegex(ValueError, "line 4"):
            require_equal(out.replace(b"cx q[40]", b"cx q[41]", 1), out, "CZ")
