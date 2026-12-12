"""Independent unpacking and negative checks for the 100-wire rewrite proof."""

import re
import unittest

from scripts.check_rewrites import (
    BASE,
    DATA,
    binding,
    encode,
    intervals,
    marked,
    source,
    split,
)


def unpack(count, value, guarded):
    # Cross-check the generator without importing the compiler or translator.
    gates = []
    for _ in range(int(count)):
        value, item = divmod(value, 1 << 16)
        tag, ab = divmod(item, 10000)
        x, y = divmod(ab, 100)
        kind = ["x", "cx", "z", "cz", "t", "tdg"][tag]
        g = f"{kind} q[{x}]"
        if kind in ("cx", "cz"):
            g += f", q[{y}]"
        elif y:
            raise ValueError("nonzero padding")
        gates.append("if (m == 1) { " + g + "; }" if guarded else g + ";")
    if value:
        raise ValueError("unused high bits")
    return reversed(gates)


def independent(data):
    result = []
    for ctrl, n, p, m, q in re.findall(
        r"⟨(false|true), (\d+), 0x([0-9a-f]+), (\d+), 0x([0-9a-f]+)⟩", data.decode()
    ):
        result.append("// literal")
        result.extend(unpack(n, int(p, 16), ctrl == "true"))
        result.append("// optimized")
        result.extend(unpack(m, int(q, 16), ctrl == "true"))
    return ("\n".join(result) + "\n").encode("ascii")


class Rewrites(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.a = (BASE / "baseline.qasm").read_bytes()
        cls.b = (BASE / "circuit.qasm").read_bytes()
        cls.data = DATA.read_bytes()
        cls.pairs = intervals(cls.a, cls.b)

    def test_all_intervals(self):
        stream = independent(self.data)
        self.assertEqual(stream, marked(self.pairs))
        result = binding(self.a, self.b, self.data, stream)
        self.assertEqual(result["unchanged"], 2439)
        self.assertEqual(result["changed"], {"if": 79, "wire": 412, "phase": 41})
        self.assertEqual(result["original_ops"] - result["replaced_ops"], 8538)
        self.assertEqual(
            result["stream_sha256"],
            "7d4c2ed286408fdfd84485ec879c1fd8b1a275a78245c4c0c1fb7bf400b04277",
        )

    def test_predicates_and_context(self):
        lft = ["h q[19];", "m[0] = measure q[19];", "if (m == 1) { x q[19]; }"]
        with self.assertRaisesRegex(ValueError, "measurement prefix"):
            split(lft, [lft[0], "m[0] = measure q[89];", lft[2]])
        with self.assertRaisesRegex(ValueError, "H suffix"):
            split(
                [lft[0], "t q[19];", lft[0], "sdg q[19];"],
                [lft[0], "t q[19];", lft[0], "s q[19];"],
            )
        for line in [
            "x q[1];",
            "if (m == 0) { x q[1]; }",
            "if (m == 1) { z q[1]; x q[2]; }",
        ]:
            with self.assertRaises(ValueError):
                encode("if", [line])
        for bad in ["cx q[0], q[0];", "x q[100];", "t q[-1];", "h q[4];", "z q[01];"]:
            with self.assertRaises(ValueError):
                encode("wire", [bad])

    def test_coordinated_change_of_unchanged_text(self):
        a, b = (
            s.replace(b"cx q[49], q[0];", b"cx q[48], q[0];", 1)
            for s in (self.a, self.b)
        )
        self.assertEqual(source(intervals(a, b)), self.data)
        with self.assertRaisesRegex(ValueError, "unreviewed assembly"):
            binding(a, b, self.data)

    def test_changed_phase_or_control(self):
        stream = independent(self.data)
        for old, new in ((b"tdg ", b"t "), (b"m == 1", b"m == 0")):
            self.assertIn(old, stream)
            with self.assertRaisesRegex(ValueError, "render"):
                binding(self.a, self.b, self.data, stream.replace(old, new, 1))
        with self.assertRaisesRegex(ValueError, "intervals disagree"):
            binding(self.a, self.b, self.data.replace(b"false,", b"true,", 1))
