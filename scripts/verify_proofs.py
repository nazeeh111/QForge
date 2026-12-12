"""Check protected statements and the bridge from published circuit bundles."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qforge import check
from qforge.lean import source


def locked_sources():
    for name in ("asin", "atan"):
        spec = check.load(ROOT / "examples" / f"{name}.json")
        bundle = ROOT / "certificates" / name
        lean = ROOT / "proofs" / "QForge" / f"{name.capitalize()}.lean"
        if source(spec, bundle).encode() != lean.read_bytes():
            raise ValueError("byte mismatch: " + name)
    subprocess.run([sys.executable, ROOT / "scripts/real_cases.py", "--check"], check=True)
    for path in (
        sorted((ROOT / "proofs").glob("QForge*.lean"))
        + sorted((ROOT / "proofs/QForge").glob("*.lean"))
        + sorted((ROOT / "proof-real").glob("*.lean"))
    ):
        text = path.read_text()
        if re.search(
            r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|ofReduceBool)\b", text
        ):
            raise ValueError("unexpected declaration or proof escape: " + path.name)
        print(sha256(path.read_bytes()).hexdigest(), path.relative_to(ROOT))


def audit(what):
    if what == "real":
        modules = ["Examples"]
        names = ["Enclosures.atan_grid", "Enclosures.asin_grid"]
        folder = ROOT / "proof-real"
    elif what == "circuits":
        modules = ["QForge"]
        names = ["QForge.sound", "QForge.coherent", "QForge.erase_branch"]
        folder = ROOT / "proofs"
        for f in ("asin", "atan"):
            digest = check.load(ROOT / "certificates" / f / "certificate.json")["circuit_sha256"]
            names.extend(
                f"QForge.Checked_{digest[:20]}.{kind}"
                for kind in ["correct", "superposition", "resources"]
            )
    else:
        raise ValueError(what)
    query = "\n".join(
        ["import " + m for m in modules] + ["#print axioms " + name for name in names]
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=folder,
        input=query + "\n",
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    )
    found = {}
    for name, items in re.findall(
        r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        proc.stdout,
    ):
        axioms = sorted(s.strip() for s in items.split(",") if s.strip())
        if set(axioms) - {"Classical.choice", "propext", "Quot.sound"}:
            raise ValueError("unauthorized axiom in " + name)
        found[name] = axioms
    if sorted(found) != sorted(names):
        print(proc.stdout)
        raise ValueError("incomplete axiom query")
    for name in names:
        print("DEPENDENCIES", name, " ".join(found[name]))


if __name__ == "__main__":
    locked_sources()
    for kind in sys.argv[1:]:
        audit(kind)
