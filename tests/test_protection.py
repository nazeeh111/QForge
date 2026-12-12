"""Regression probes from the independent circuit audit."""

import shutil
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge import check
from qforge.lean import source
from scripts.verify_proofs import ROOT, pinned_sources


class Protection(unittest.TestCase):
    def test_alternate_decomposition_cost(self):
        with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            d = Path(tmp) / "trial"
            shutil.copytree(ROOT / "certificates/atan", d)
            text = (
                (d / "circuit.qasm").read_text().replace("// 0\n", "// 0\nt q[6];\ntdg q[6];\n", 1)
            )
            (d / "circuit.qasm").write_text(text)
            ir = check.load(d / "circuit.json")
            cert = check.load(d / "certificate.json")
            cert["qasm_sha256"] = sha256(text.encode()).hexdigest()
            cert["resources"] = check.parse_assembly(text, ir["qubits"], ir["ops"])
            (d / "certificate.json").write_bytes(check.canonical(cert))
            s = check.load(ROOT / "examples/atan.json")
            self.assertEqual(check.check(d, s)["resources"]["t"], 202)
            with self.assertRaisesRegex(check.Rejected, "macro cost"):
                source(s, d)

    def test_changed_guard_and_coordinated_rewrite(self):
        pinned_sources(ROOT)
        with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            d = Path(tmp)
            for name in ["proofs", "proof-real", "examples"]:
                shutil.copytree(ROOT / name, d / name, ignore=shutil.ignore_patterns(".lake"))
            path = d / "proofs/QForge/Semantics.lean"
            before = path.read_text()
            path.write_text(before.replace("l.either s.bad (l.flip (q t) (prod a b))", "s.bad"))
            with self.assertRaisesRegex(ValueError, "pin mismatch"):
                pinned_sources(d)
            path.write_text(before)
            # Even perfect agreement with a weakened generator cannot change
            # a hash measured independently at the reviewed public revision.
            for name in ("Asin", "Atan"):
                path = d / f"proofs/QForge/{name}.lean"
                text = path.read_text()
                path.write_text(
                    text.split("theorem superposition")[0]
                    + "theorem superposition : True := by trivial\n"
                )
            with self.assertRaisesRegex(ValueError, "pin mismatch"):
                pinned_sources(d)


if __name__ == "__main__":
    unittest.main()
