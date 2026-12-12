"""Regression probes from the independent circuit audit."""

import shutil
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge import check
from qforge.lean import source
from scripts.check_gates import LIBRARY, dictionary, generated
from scripts.check_wide_lean import binding
from scripts.verify_proofs import ROOT, audit_segmented, pinned_sources


class Protection(unittest.TestCase):
    def test_lean_dictionary_phase_is_bound_to_bytes(self):
        raw = LIBRARY.read_text()
        folder = ROOT / "certificates/atan"
        self.assertEqual(generated(dictionary(raw), folder)["r0"], 25)
        flipped = raw.replace("| .r0 => [.phase 2 6,", "| .r0 => [.phase 2 2,", 1)
        with self.assertRaisesRegex(ValueError, "disagrees with the Lean dictionary"):
            generated(dictionary(flipped), folder)

    def test_exact_lean_instruction_order(self):
        wire = (ROOT / "certificates/atan25/circuit.json").read_bytes()
        ir = check.load(ROOT / "certificates/atan25/circuit.json")
        stream = "".join(" ".join(map(str, op)) + "\n" for op in ir["ops"]).encode("ascii")
        self.assertEqual(binding(stream, wire)["gates"], 59600)
        # Replacing a relative-phase gate by its inverse leaves its Boolean
        # action and T count unchanged, but changes the circuit's phase.
        with self.assertRaisesRegex(ValueError, "gate stream"):
            binding(stream.replace(b"r0 ", b"r1 ", 1), wire)
        with self.assertRaisesRegex(ValueError, "gate stream"):
            binding(stream + b"x 12\n", wire)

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

    def test_scalar_only_cannot_pass_release_audit(self):
        with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            folder = Path(tmp)
            for name in ("certificate.json", "spec.json"):
                shutil.copyfile(ROOT / "certificates/atan25" / name, folder / name)
            with self.assertRaises(FileNotFoundError):
                audit_segmented(folder)
            cert = check.load(folder / "certificate.json")
            cert["circuit_sha256"] = "0" * 64
            cert["recoded"] = False
            (folder / "certificate.json").write_bytes(check.canonical(cert))
            with self.assertRaisesRegex(ValueError, "unreviewed"):
                audit_segmented(folder)

    def test_end_to_end_pin(self):
        with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            root = Path(tmp)
            for name in ("proofs", "proof-real", "examples", "reference"):
                shutil.copytree(ROOT / name, root / name, ignore=shutil.ignore_patterns(".lake"))
            for file, source, target in (
                ("WireSpec", "∀ b : ℕ, b < 33554432", "∀ b : ℕ, b < 1"),
                ("WireBranch", "spin (r && (q x && q y))", "spin false"),
                ("WireResources", "16472", "16473"),
                ("WireCoherent", "Branch.Evolves circuit", "Branch.Evolves []"),
                ("Primitive", "spin (m && (q x && q y))", "spin false"),
                ("Ports", "j.testBit 1", "j.testBit 0"),
                ("Expand", ".ifCZ a b", ".ifCZ b t"),
                ("PrimitiveOracle", "execute program r m", "execute [] r m"),
                ("PrimitiveSizes", "109162", "109163"),
                ("ExportPrimitives", "WideAtan.program", "[]"),
                ("SmallPhysical", "16 ≤ x", "1 ≤ x"),
                ("PrimitiveNorm", "∑' d : Bits", "∑' d : ℕ"),
                ("SmallNorm", "execute (primitives gs)", "execute []"),
                ("Normalize", "visit (root^6)", "visit (root^2)"),
                ("ExportNormalize", "expand cmd", "[cmd]"),
                ("ParityTruth", "Fin 100", "Fin 99"),
                ("ParityAction", "visit (root^7)", "visit (root^1)"),
                ("ParityCheck", "samePhases s.neg t.neg", "true"),
                ("ParityData", "0x3f1f", "0x3f1e"),
                ("ParityKernel", "part0.all accept", "part1.all accept"),
                ("ParityRelease", "Item.right context", "Item.left context"),
                ("ExportRewrites", "i.controlled i.right", "i.controlled i.left"),
            ):
                with self.subTest(file=file):
                    path = root / f"proof-real/{file}.lean"
                    original = path.read_text()
                    self.assertIn(source, original)
                    path.write_text(original.replace(source, target, 1))
                    with self.assertRaisesRegex(ValueError, "pin mismatch"):
                        pinned_sources(root)
                    path.write_text(original)

    def test_changed_guard_and_coordinated_rewrite(self):
        pinned_sources(ROOT)
        with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            d = Path(tmp)
            for name in ["proofs", "proof-real", "examples", "reference"]:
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
