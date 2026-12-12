"""Probe phase interference, normalized records and grid coordinate generation."""

import json
import unittest
from pathlib import Path

from scripts import primitive_paths as path
from scripts import replay_primitives as replay

ROOT = Path(__file__).resolve().parents[1]
HEADER = 'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[3] q;\nbit[1] m;\n'


def interpret(lines, bits=(10, 12, 0), count=4):
    raw = (HEADER + "\n".join(lines) + "\n").encode()
    width, ops = path.parse(raw)
    return path.run(width, ops, bits, count)


def word(planes, i):
    return sum(((plane >> i) & 1) << j for j, plane in enumerate(planes))


class Paths(unittest.TestCase):
    def test_interference_including_swapped_paths(self):
        h, x, z = ("h q[0];", "x q[0];", "z q[0];")
        self.assertEqual(interpret([h, z, h]), [5, 12, 0])
        # H X H = Z. Swapping the two paths can change phase without
        # changing any of the observed bits.
        self.assertEqual(interpret([h, x, h, z]), [10, 12, 0])
        self.assertEqual(interpret([h, "cx q[1], q[0];", h, "cz q[0], q[1];"]), [10, 12, 0])
        with self.assertRaisesRegex(ValueError, "phase"):
            interpret([h, x, h])
        with self.assertRaisesRegex(ValueError, "interference"):
            interpret([h, "s q[0];", h])
        with self.assertRaisesRegex(ValueError, "coordinates"):
            interpret([h, "cx q[0], q[1];", h])
        with self.assertRaisesRegex(ValueError, "unclosed"):
            interpret([h])

    def test_phase_exponents(self):
        for tag, step in (("t", 1), ("tdg", -1), ("s", 2), ("sdg", -2), ("z", 4)):
            # All eight starting phases, on both values of the target.
            phases = replay.planes(range(16), 3)
            path.act([0xFF00], phases, tag, 0, 0, 0xFFFF)
            self.assertEqual(
                [word(phases, i) for i in range(16)],
                [(i + step * (i // 8)) % 8 for i in range(16)],
            )

    def test_erasure(self):
        project = ["h q[2];", "m[0] = measure q[2];"]
        sign = "if (m == 1) { cz q[0], q[1]; }"
        reset = "if (m == 1) { x q[2]; }"
        bits = [10, 12, 8]
        self.assertEqual(interpret(project + [sign, reset], bits), [10, 12, 0])
        self.assertEqual(interpret(project + [sign, reset, "x q[1];"], bits), [10, 3, 0])
        for extra in ([reset], [sign], [reset, "x q[0];"]):
            with self.assertRaisesRegex(ValueError, "record-dependent"):
                interpret(project + extra, bits)
        with self.assertRaisesRegex(ValueError, "projection"):
            interpret(project[1:], bits)
        with self.assertRaisesRegex(ValueError, "conditional"):
            interpret([sign], bits)

    def test_actual_assemblies_without_macro_comments(self):
        for name in ("atan", "asin"):
            folder = ROOT / "certificates" / name
            cert = json.loads((folder / "certificate.json").read_bytes())
            raw = (folder / "circuit.qasm").read_bytes()
            stripped = b"".join(
                line for line in raw.splitlines(keepends=True) if not line.startswith(b"//")
            )
            self.assertEqual(path.parse(raw), path.parse(stripped))
            result = replay.check(folder, name, cert, False)
            self.assertEqual(result["cartesian_pairs"], 4096)

    def test_input_dependent_projection_order(self):
        project = "m[0] = measure q[2];"
        reset = "if (m == 1) { x q[2]; }"
        self.assertEqual(interpret(["h q[2];", "x q[2];", project, reset]), [10, 12, 0])
        # Input-dependent path exchange changes the phase and a spectator
        # bit. The correction applies to outcome one, whichever path that is.
        program = [
            "h q[2];",
            "cx q[0], q[2];",
            "z q[2];",
            "cx q[2], q[1];",
            project,
            "if (m == 1) { x q[1]; }",
            "if (m == 1) { z q[2]; }",
            reset,
        ]
        self.assertEqual(interpret(program), [10, 12, 0])
        with self.assertRaisesRegex(ValueError, "record-dependent"):
            interpret(program[:-2] + [reset])
        with self.assertRaisesRegex(ValueError, "projection"):
            interpret(["h q[0];", project])

    def test_register_order(self):
        for body in (
            "cx q[0], q[0];",
            "x q[3];",
            "cx q[2];",
            "x q[00];",
            "if (m == 0) { x q[1]; }",
            "reset q[1];",
        ):
            with self.assertRaises(ValueError):
                interpret([body])


class Packed(unittest.TestCase):
    def test_signed_word_transpose(self):
        for k in (3, 6, 11, 17, 25):
            for n in (1, 3, 7, 9, 32, 257):
                mask = (1 << k) - 1
                values = [(2614321 * i - 831307) & mask for i in range(n)]
                bits = replay.planes(values, k)
                self.assertEqual([word(bits, i) for i in range(n)], values)

    def test_all_accumulator_values(self):
        for k in (4, 5, 6, 8):
            scale = 1 << (k - 2)
            xs = list(range(1, scale + 1))
            zs = [(3 * x) // 2 for x in xs]
            start, end, n = replay.batch(k, xs, zs)
            modulus = 1 << k
            seen = {}
            for i in range(n):
                b = word(start[:k], i)
                x = word(start[k:], i)
                signed = x if x < modulus // 2 else x - modulus
                self.assertEqual(word(end[k:], i), x)
                self.assertEqual(word(end[:k], i), (b + int(3 * signed / 2)) % modulus)
                seen.setdefault(signed, set()).add(b)
            origin = replay.accumulators(k, [0] * k, 3, 2)
            seen[0] = {word(origin, i) for i in range(2)}
            self.assertEqual(set(seen), set(range(-scale, scale + 1)))
            for pair in seen.values():
                a, b = pair
                self.assertEqual(a ^ b, modulus // 2)
            self.assertEqual(set.union(*seen.values()), set(range(modulus)))


if __name__ == "__main__":
    unittest.main()
