"""Exercise errors through the public command and verify documented requests."""

import io
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge import check, cli

ROOT = Path(__file__).resolve().parents[1]


class Interface(unittest.TestCase):
    def test_reject_before_creating_output(self):
        with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            src = Path(tmp) / "invalid.json"
            out = Path(tmp) / "out"
            for bad in [
                "{}",
                '{"bits":3,"function":"tan"}',
                '{"bits":0}',
                "[]",
                '{"function":"poly","bits":6}',
            ]:
                src.write_text(bad)
                log = io.StringIO()
                with redirect_stderr(log):
                    code = cli.main(["compile", str(src), "-o", str(out)])
                self.assertEqual(code, 1)
                self.assertIn("cannot compile", log.getvalue())
                self.assertFalse(out.exists())

    def test_polynomial_specification(self):
        spec = ROOT / "examples/polynomial.json"
        with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            out = Path(tmp) / "p"
            with redirect_stdout(io.StringIO()):
                self.assertEqual(cli.main(["compile", str(spec), "-o", str(out)]), 0)
            report = check.check(out, check.load(spec))
            self.assertEqual(report["valid_inputs"], 27)
            self.assertEqual(report["resources"]["measurements"], 0)
            self.assertEqual(report["columns"], 4096)


if __name__ == "__main__":
    unittest.main()
