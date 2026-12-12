import unittest

from scripts.check_primitive_lean import (
    ASSEMBLY,
    PROGRAMS,
    ROOT,
    all_bindings,
    binding,
    executable,
)


class PrimitiveBinding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = ASSEMBLY.read_bytes()
        cls.stream = executable(cls.raw)

    def test_sweep_size(self):
        self.assertEqual(binding(self.stream, self.raw)["primitives"], 109162)

    def test_complete_export(self):
        streams = [
            executable((ROOT / "certificates" / name / "circuit.qasm").read_bytes(), name)
            for name in PROGRAMS
        ]
        full = b"".join(streams)
        self.assertEqual(set(all_bindings(full)), {"asin", "atan", "atan25"})
        with self.assertRaisesRegex(ValueError, "missing"):
            all_bindings(streams[0])
        with self.assertRaisesRegex(ValueError, "differs"):
            all_bindings(streams[0] + streams[2] + streams[1])

    def test_equally_priced_changes(self):
        for before, after in [
            (b"cx q[49], q[25];", b"cx q[25], q[49];"),
            (b"tdg q[", b"t q["),
            (b"if (m == 1)", b"if (m == 0)"),
            (b"m[0] = measure q[72];", b"m[0] = measure q[71];"),
        ]:
            with self.subTest(term=before):
                self.assertIn(before, self.raw)
                with self.assertRaisesRegex(ValueError, "differs"):
                    binding(self.stream, self.raw.replace(before, after, 1))

    def test_coordinated_change(self):
        raw = self.raw.replace(b"tdg q[", b"t q[", 1)
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            binding(executable(raw), raw)

    def test_comment_is_not_an_instruction(self):
        with self.assertRaisesRegex(ValueError, "label"):
            executable(self.raw.replace(b"// 1\n", b"// 1\n// 1\n", 1))
        with self.assertRaisesRegex(ValueError, "encoding"):
            executable(self.raw.replace(b"// 1\n", b"// 1\rx q[0];\n", 1))
        with self.assertRaisesRegex(ValueError, "size"):
            binding(self.stream + b"x q[3];\n", self.raw + b"x q[3];\n")
