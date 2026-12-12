"""Endpoint and pin regressions for the optional numerical replay."""

import unittest
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge.k25 import grid
from scripts import atan_grid
from scripts import verify_margins as margins


class Margins(unittest.TestCase):
    def test_separating_examples(self):
        for name, x, z, lo in (
            ("asin25", 3932278, 4092728, 124991020),
            ("atan25", 3252224, 3102562, 120303105),
        ):
            with self.subTest(name=name):
                margins.lower_witness(name, x, z, F(lo, 10**15))
                with self.assertRaisesRegex(ValueError, "not separated"):
                    margins.lower_witness(name, x, z, F(lo + 2, 10**15))
                with self.assertRaisesRegex(ValueError, "exact inputs"):
                    margins.lower_witness(name, x, z, lo / 10**15)

    def test_cannot_loosen_grid(self):
        for units in (-1, True, margins.UNITS // 8_000_000 + 1):
            with self.assertRaisesRegex(ValueError, "invalid test radius"):
                grid.check_grid(None, None, radius_units=units)
        for value in (F(-1), 0.0, F(1, 8_000_000)):
            with self.assertRaisesRegex(ValueError, "invalid test radius"):
                atan_grid.verify(
                    margins.ROOT / "examples/atan25.json",
                    margins.ROOT / "certificates/atan25",
                    tighter=value,
                )

    def test_pin_includes_both_circuit_files(self):
        for name in ("asin25", "atan25"):
            folder = margins.ROOT / "certificates" / name
            margins.pinned(name, folder)
            with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
                changed = Path(tmp)
                for file in folder.iterdir():
                    (changed / file.name).write_bytes(file.read_bytes())
                (changed / "circuit.qasm").write_bytes(b"")
                with self.assertRaisesRegex(ValueError, "circuit.qasm"):
                    margins.pinned(name, changed)
                (changed / "certificate.json").write_text("{}")
                with self.assertRaisesRegex(ValueError, "different certificate"):
                    margins.pinned(name, changed)
