"""Independent integer-grid controls for the proposal and resolution paths."""

import io
import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from qforge import check, cli, compiler
from qforge.resolution import resolution

ROOT = Path(__file__).resolve().parents[1]
SPECS = json.loads((ROOT / "results/heldout.json").read_bytes())["specs"]
ASIN, ATAN = SPECS["stress-asin"], SPECS["stress-atan"]


class Resolution(unittest.TestCase):
    def test_all_small_study_inputs(self):
        self.assertEqual(check.load(ROOT / "examples/asin-grid-limit.json"), ASIN)
        self.assertEqual(len(SPECS), 14)
        for name, spec in SPECS.items():
            with self.subTest(name=name):
                report = resolution(spec)
                self.assertEqual(report["spec_sha256"], check.digest(spec))
                self.assertEqual(report["valid_inputs"], len(check.specification(spec)))
                if name == "stress-asin":
                    self.assertEqual(report["status"], "blocked")
                    self.assertGreater(F(report["lower"]), F(1, 1000))
                    self.assertLessEqual(F(report["upper"]), F(report["checked_tolerance"]))
                else:
                    self.assertEqual(report["status"], "fits")
                    self.assertLessEqual(F(report["upper"]), F(spec["tolerance"]))

    def test_lean_endpoint_and_separate_relaxed_request(self):
        endpoint = resolution(dict(ASIN, domain=["1", "1"]))
        self.assertGreater(F(endpoint["lower"]), F(3, 56))
        report = resolution(ASIN)
        witness = report["witness"]
        self.assertEqual(F(witness["input"]), F(witness["signed_input"], 8))
        x, center, radius = (F(witness[k]) for k in ("input", "center", "radius"))
        self.assertTrue(check.contains(ASIN, x, center, radius))
        for word in range(-16, 16):
            self.assertGreater(abs(F(word, 8) - center) - radius, F(1, 1000))
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "fresh"
            other = dict(ASIN, tolerance=report["checked_tolerance"])
            self.assertEqual(compiler.compile_to(other, directory)["columns"], 1024)
            with self.assertRaisesRegex(check.Rejected, "different specification"):
                check.check(directory, ASIN)

    def test_both_sides_of_exact_signed_half_step_compile(self):
        with TemporaryDirectory() as tmp:
            for n in range(-1, 2):
                for sign in (-1, 1):
                    for domain in (["0", "0"], ["-1", "1"]):
                        constant = sign * (F(1, 16) + F(n, 10**20))
                        spec = dict(ASIN, function="poly", coefficients=[str(constant)],
                                    tolerance="1/16", domain=domain)
                        words = {w for w in range(-16, 16) if abs(F(w, 8) - constant) <= F(1, 16)}
                        report = resolution(spec)
                        self.assertEqual(report["status"], "fits")
                        folder = Path(tmp) / report["spec_sha256"]
                        self.assertEqual(compiler.compile_to(spec, folder)["columns"], 1024)
                        cert = check.load(folder / "certificate.json")
                        for u in check.specification(spec):
                            self.assertIn(check.signed(cert["table"][u % 32], 5), words)

    def test_documented_decimal_and_mutated_table(self):
        spec = check.load(ROOT / "examples/half-step.json")
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "out"
            self.assertEqual(compiler.compile_to(spec, path)["columns"], 1024)
            cert = check.load(path / "certificate.json")
            self.assertEqual(cert["table"][0], 1)
            cert["table"][0] = 0
            (path / "certificate.json").write_bytes(check.canonical(cert))
            with self.assertRaisesRegex(check.Rejected, "unproved error at signed input 0"):
                check.check(path, spec)

    def test_polynomial_minimum_against_all_signed_output_words(self):
        # Negative endpoint -2 is exactly representable. Positive 2 is outside the grid.
        for c in ("-2", "2", "-9", "17/16", "0.06250000000000000001"):
            for slope in (0, "1/11"):
                spec = dict(ASIN, function="poly", coefficients=[c, slope], tolerance="1/16")
                exact = max(min(abs(F(c) + F(slope) * x / 8 - F(w, 8)) for w in range(-16, 16))
                            for x in range(-8, 9))
                result = resolution(spec)
                self.assertEqual(F(result["lower"]), exact)
                self.assertEqual(F(result["upper"]), exact)
                self.assertEqual(result["status"], "fits" if exact <= F(1, 16) else "blocked")
                if exact > 2:
                    self.assertIsNone(result["checked_tolerance"])

    def test_short_exponent_survives_certificate_serialization(self):
        spec = dict(ASIN, function="poly", coefficients=[0], tolerance="1e-99", budget=1)
        with TemporaryDirectory() as tmp:
            result = compiler.compile_to(spec, Path(tmp) / "tiny")
        self.assertEqual(F(result["error_bound"]), F(1, 10**99))

    def test_sine_cosine_square_root_and_domain_edges(self):
        for name, x, z in [("sin", "0", 0), ("cos", "0", 1), ("sqrt", "1/4", F(1, 2))]:
            spec = dict(ASIN, function=name, domain=[x, x], tolerance=0)
            result = resolution(spec)
            self.assertEqual(result["status"], "fits")
            self.assertEqual(F(result["witness"]["increment"]), z)
            self.assertEqual(F(result["upper"]), 0)

    def test_unknown_is_neither_a_fit_nor_an_obstruction(self):
        spec = dict(ASIN, domain=["1", "1"], tolerance="0.0542036732")
        result = resolution(spec)
        self.assertEqual(result["status"], "unresolved")
        self.assertLess(F(result["lower"]), F(spec["tolerance"]))
        self.assertGreater(F(result["upper"]), F(spec["tolerance"]))
        with patch("qforge.resolution.values", return_value={8: 0}):
            result = resolution(spec)
        self.assertEqual(result["status"], "unresolved")
        self.assertIsNone(result["checked_tolerance"])
        with patch("qforge.resolution.values", return_value={}):
            with self.assertRaisesRegex(check.Rejected, "incomplete"):
                resolution(spec)

    def test_search_exhaustion_diagnostic_and_exit_codes(self):
        with TemporaryDirectory() as tmp:
            spec = Path(tmp) / "request with spaces.json"
            destination = Path(tmp) / "bundle"
            for request, exit_code, diagnostic in [
                (ASIN, 2, "Grid obstruction"),
                (dict(ATAN, workspace=0), 0, "scalar grid fits"),
                (dict(ASIN, domain=["1", "1"], tolerance="0.0542036732"), 3, "inconclusive"),
            ]:
                spec.write_bytes(check.canonical(request))
                report = io.StringIO()
                with redirect_stdout(report):
                    self.assertEqual(cli.main(["resolution", str(spec)]), exit_code)
                self.assertEqual(json.loads(report.getvalue())["spec_sha256"], check.digest(request))
                error = io.StringIO()
                with redirect_stderr(error):
                    self.assertEqual(cli.main(["compile", str(spec), "-o", str(destination)]), 2)
                self.assertIn(diagnostic, error.getvalue())
                self.assertIn("qforge resolution", error.getvalue())
                self.assertFalse(destination.exists())
        with redirect_stderr(io.StringIO()):
            self.assertEqual(cli.main(["resolution", str(ROOT / "examples/atan25.json")]), 1)
