"""Two relative-phase faults that a classical truth table cannot detect."""

import json
import unittest
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
BITS = 25
MASK = (1 << BITS) - 1


def column(ops, signed_input):
    # The chosen inputs use an initially zero accumulator. The circuit's
    # arbitrary-accumulator theorem is independent of these regression cases.
    word = (signed_input & MASK) << BITS
    sign = 0
    missing_cz = None
    wrong_adjoint = None
    for i, (gate, *args) in enumerate(ops):
        target = args[-1]
        t = word >> target & 1
        if gate == "x":
            delta = 1
        elif gate == "cx":
            delta = word >> args[0] & 1
        else:
            delta = (word >> args[0]) & (word >> args[1]) & 1
            if (gate == "and" and t) or (gate == "unand" and t != delta):
                raise ValueError("invalid clean or erase column")
            if gate in ("r0", "r1"):
                sign ^= delta & (t ^ (gate == "r1"))
        if i == 73:
            if gate != "unand" or args != [71, 47, 72]:
                raise ValueError("measurement witness changed")
            # For outcome 1, omitting the CZ leaves (-1)^(a*b).
            missing_cz = delta
        if i == 26276:
            if gate != "r0" or args != [24, 25, 86]:
                raise ValueError("adjoint witness changed")
            # The signs differ by (a*b*t) XOR (a*b*(1-t)) = a*b.
            wrong_adjoint = delta
        word ^= delta << target
    if word >> BITS != (signed_input & MASK) or sign:
        raise ValueError("input, scratch or phase changed")
    return missing_cz, wrong_adjoint


class PhaseWitness(unittest.TestCase):
    def test_recoding_preserves_the_control_sequence(self):
        def controls(qasm):
            return b"".join(
                line for line in qasm.splitlines(keepends=True) if line.startswith((b"m[", b"if ("))
            )

        published = (ROOT / "certificates/atan25/circuit.qasm").read_bytes()
        with ZipFile(ROOT / "results/segmented.zip") as archive:
            self.assertEqual(archive.read("joint/circuit.qasm"), published)
            reference = controls(archive.read("fold-residual/circuit.qasm"))
        self.assertEqual(controls(published), reference)
        self.assertEqual(reference.count(b"= measure"), 2132)
        self.assertEqual(reference.count(b"if ("), 4264)
        self.assertEqual(
            sha256(reference).hexdigest(),
            "6858ad0bf58a7f21c6b3cb8ace612aceded4b026c1ca6cc7a32f4e578d2c93c9",
        )

    def test_relative_signs(self):
        ops = json.loads((ROOT / "certificates/atan25/circuit.json").read_bytes())["ops"]
        base = column(ops, -8388608)
        adjacent = column(ops, -8388607)
        other = column(ops, -8298495)
        self.assertEqual(base[0] ^ adjacent[0], 1)
        self.assertEqual(base[1] ^ other[1], 1)


if __name__ == "__main__":
    unittest.main()
