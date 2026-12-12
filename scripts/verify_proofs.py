"""Check protected statements and the bridge from published circuit bundles."""

import re
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qforge import check
from qforge.lean import source

# The six-bit sources and original manifests were measured from Git objects
# at 6aa18b2ac146630ec86b75b867d027bf2b75522d. The expanded build roots
# and 25-bit sources are separately locked here. Trust this checker from an
# independent checkout. A certificate never supplies the accepted pins.
PINNED = {
    "proof-real/Resolution.lean": "da0913026b5eec48002d6845aa69c7c81e67bcf1e4df78e1db6fc7a92b0bada9",
    "proof-real/LocalGates.lean": "6b6b2a7f61442a1b900dcb9ace6d000a10d748ef48da6b5ce6df0204e48f8b00",
    "proof-real/AtanArithmetic.lean": "e645dcae4f1fb83cdd66dbbf1cb0182d49a9170dec845b3958d4aedc8e3ea687",
    "examples/atan25.json": "9c693e92bbb8bbd8fc788662a63801cd7e64839de97c265affbe185a850e7f3a",
    "examples/asin25.json": "a7483d9ad3c415a88b7c3fa0437194e173e07e3d66fec9fce430ec3c28d5f5a6",
    "proof-real/AtanCertificate.lean": "746e57f0ee7d41fa782d58dddcd4b1a137040fe694026ea67128d1dc18923ab8",
    "proof-real/AtanChord.lean": "e8a2d618231e64bbf976b771a651c29d3ab556354fde3a4bcef8327460a800e8",
    "proof-real/AtanEndpoints.lean": "2994c973deb312bef3f77a49cd49fe2600f71ba2d787d3f7f4384eb5d1a1e807",
    "proof-real/CheckedAtan.lean": "d9528c476fb46bc5244eaf02044f449fbdddf2f9441dca382eb953f089aa10d4",
    "proof-real/Recoding.lean": "d5b8791d5bd7b1f87a4e1f4970576c94db500154c77707aae9e664d89772f280",
    "examples/asin.json": "38263dca19bce1815ee7c1e25fd526031ab397249389e9668dcc518458c8b14a",
    "examples/atan.json": "edd1efeb8773bc11c929fefb0052bd3f8cf5b541299a813c9d0556fd2ecfc339",
    "proof-real/Enclosures.lean": "19157c8a6621b48ec69f049788819d612f38db15cb95b90fd0ac0abf6ef64612",
    "proof-real/Examples.lean": "2c93701307271f0908eb7d3cf03ff42d09f6166d60d81e31ea74028f268f02ed",
    "proof-real/lake-manifest.json": "d62f9500474bb2eae7ed31500f6ba2a8c55567544a308effed203bb5290c54a8",
    "proof-real/lakefile.toml": "ddc0757da55cdc4aeef5791ffdbb4baf85a568308b896107b9d0de054c9376bf",
    "proof-real/lean-toolchain": "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71",
    "proofs/QForge.lean": "9b6a6c3f6bbb0babb6c9283c8b7a5bf634f01370202a5baf01eb5586a517f133",
    "proofs/QForge/Asin.lean": "fce8755a2de58fe4e3c8f9a1bf8739bd6888f2c4e6cbb977dc43339c61a4fa2c",
    "proofs/QForge/Atan.lean": "c1a6a348c4f3f4bf72e93d1b2aebc8d80d57c80d710d9a3f73d66fa38d110e3f",
    "proofs/QForge/Semantics.lean": "26fb370e5e21dacb5e42119a1cfbe6213be8109492a6fd178f4c4646e4cbeb51",
    "proofs/lake-manifest.json": "eff9349a252a4a6b4740227143f88caf81b1a5112d69a74d7fefbd87adfc5885",
    "proofs/lakefile.toml": "56271ddae90d201722532692a35d2ff9703a3372b7d54808ddfb3a452e18a0b2",
    "proofs/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
}


def pinned_sources(root):
    for relative, digest in PINNED.items():
        path = root / relative
        if path.is_symlink() or sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("protected source pin mismatch: " + relative)


def audit_segmented(bundle):
    # Pin the reviewed bytes, then require the actual circuit, its cost
    # and the coefficient proof together. Scalar-only checks remain available
    # through qforge-check for callers explicitly requesting that subset.
    proof = bundle / "certificate.json"
    if (
        sha256(proof.read_bytes()).hexdigest()
        != "051b4ab41002a2f639d0d2456faacd2a72e43705f59339ed61bd211f7db9124f"
    ):
        raise ValueError("unreviewed arctangent certificate")
    check.check(bundle, check.load(ROOT / "examples/atan25.json"))
    subprocess.run(
        [sys.executable, ROOT / "scripts/atan_proof.py", "--bundle", bundle, "--check"], check=True
    )


def locked_sources():
    pinned_sources(ROOT)
    for name in ("asin", "atan"):
        spec = check.load(ROOT / "examples" / f"{name}.json")
        bundle = ROOT / "certificates" / name
        lean = ROOT / "proofs" / "QForge" / f"{name.capitalize()}.lean"
        if source(spec, bundle).encode() != lean.read_bytes():
            raise ValueError("byte mismatch: " + name)
    subprocess.run([sys.executable, ROOT / "scripts/real_cases.py", "--check"], check=True)
    audit_segmented(ROOT / "certificates/atan25")
    subprocess.run([sys.executable, "-I", "-S", ROOT / "scripts/check_gates.py"], check=True)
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
        modules = [
            "Examples",
            "CheckedAtan",
            "Recoding",
            "AtanArithmetic",
            "LocalGates",
            "Resolution",
        ]
        names = [
            "Enclosures.atan_grid",
            "Enclosures.asin_grid",
            "CheckedAtan.signed_grid",
            "CheckedAtan.signed_arithmetic",
            "CheckedAtan.word_correct",
            "LocalGates.phases",
            "LocalGates.exact_columns",
            "LocalGates.erase",
            "Resolution.no_five_bit_asin",
            "CheckedAtan.layout_ok",
            "AtanChord.signed_bound",
            "Recoding.cancel",
            "Recoding.restore",
            "Recoding.residual",
            "Recoding.reflect",
        ]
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
    subprocess.run(["lake", "--rehash", "build"], cwd=folder, check=True)
    pinned_sources(ROOT)
    for package in check.load(folder / "lake-manifest.json")["packages"]:
        checkout = folder / ".lake/packages" / package["name"]
        head = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=checkout, text=True
        ).strip()
        changed = subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=no"], cwd=checkout
        )
        if head != package["rev"] or changed:
            raise ValueError("unexpected dependency: " + package["name"])
        print("LOCKED", package["name"], head)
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
        if name in found:
            raise ValueError("duplicate axiom report: " + name)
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
