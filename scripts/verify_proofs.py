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
    "proof-real/WireLogic.lean": "22b3dc5ed1fdf7d14f0bb4a5d15db38fddfdc2fbc1b5faab73c9d419e103c291",
    "proof-real/WireSound.lean": "b289784d206d0906e1edc1d59e41741f2e75e5d921751ecf074c8e536d9ec71b",
    "proof-real/WireLegal.lean": "70eaa2d998e5cf10b5f68aecfeb86b0e1eaa6693f087a766b5891d7c372cd4bb",
    "proof-real/WireRipple.lean": "7f4837c82a66182e65bc753d411611e425f20a7eeda3b787d53fad42a930e0ad",
    "proof-real/WireAdd.lean": "24d121fc2214d9d1f9c92b6fc6a2f8ef0ce31511581f4a26cfdef42b1e894dde",
    "proof-real/WireFold.lean": "56f87b8fa51872287729bb1baecd77e9a65b9d5ff63d9399927baa1901d0a9ce",
    "proof-real/WireTree.lean": "5193dfc3ee78232de3c0f4e439bf9597fd1f7c22603e2fd65529bd4b2e49f887",
    "proof-real/WireDigits.lean": "4028430f9d50b1b8112954a38cbf7e068c31f622e22debfa5d7f356b0250bdc2",
    "proof-real/WireLeaf.lean": "0ac123e61e4f0f29171d432d64382dc1c24a47f9bcddcecd24137374a38c0d13",
    "proof-real/WireLookup.lean": "664fe3858271fd88106de4ecd9ceaf3c706a584829fab8393cacafb2cc77f8d7",
    "proof-real/WireRegisters.lean": "cad96d6e348ae6700edbf8ec1b006c1a5276ac414098fc20f075bf9a4bfcadb4",
    "proof-real/WireLayout.lean": "b8399cb34a07bafaf8a1ecbafffc82e9fc3661e5bf5cf6c39883cdfb9e10434f",
    "proof-real/WireMultiply.lean": "0da1436e3d6e80770812204c6c2e44185a53285fa8f9875110e38733eb7217cb",
    "proof-real/WireAccumulate.lean": "52946613cdd938ebfe9bf3113389becc10ea08f3293cadc808343a1b78ab4802",
    "proof-real/WireProduct.lean": "701992b3c7f8efb9d006cf4f17a3c26e572cd276ea3b27b72a9b55989f81ff80",
    "proof-real/WireBasis.lean": "0b386f6b8dbba6b78d1f5c85daf3595612fd3145edcdfad0d796c7753a5feaa1",
    "proof-real/WireEnds.lean": "3a7d3e211f54d565b9454b8aebfcd4540d035fa1777a2c7cfea1b1413519f28a",
    "proof-real/WireTable.lean": "04476024ba50c92175948d2f04ab51717f45adfef63b761260948ff876d5ffd2",
    "proof-real/WireCertified.lean": "7acebd25cc05dfc2ff88a79118aee29f390cf050f0ce719bbdf7c361b9f52156",
    "proof-real/WireBranch.lean": "c7555e23e22bd1aefd13f2e708d92a27002d2616b1cf81b73616424f3bd52aa1",
    "proof-real/WireCoherent.lean": "18296d09afb4c6142c50de761b471269bb002ce53c500ecefb7475fcb7474e1a",
    "proof-real/WireChannel.lean": "bb796f226879e225bcd4a28dfcd94ed8a1898c8da122bf83509879eb85a3dca4",
    "proof-real/WireFees.lean": "dd437890edfed7fed523160a5548431759ef0345adcb78b7f0a9c57f34ee143d",
    "proof-real/WireShape.lean": "bf0cce30b849b01db0a11ef5992db3d20b8ae15c8b7cf3d98fe019d77ef0e148",
    "proof-real/WireCharges.lean": "88ccf53ba3d9399e4682dc3fc469ea89145646c178e9fa7790bb98b1ab1c6238",
    "proof-real/WireRows.lean": "cb4bd424ce749b3337005c9abac10ba1854228587d55f22b503073a8c0952028",
    "proof-real/WireResources.lean": "eb1f0c062cc81e86bd31061103575e01df15df6e0473bb6243f1afe1d1ba78af",
    "proof-real/WireSpec.lean": "7580b0bf9b57bf1a6036aa597147eaceeed2aad45c91caddd47d526c23a79763",
    "proof-real/Primitive.lean": "25a279071d8efb832279dbc997d270813b9ab4834b1dfe10310a27f45e1ea953",
    "proof-real/Ports.lean": "0a8fb5133afef05bd24eb33aaf81dc1a3ce292035be83d312a00d66972d2d5a0",
    "proof-real/PrimitiveLift.lean": "04bb4a443aab17cb2e07a80e005d4455a02028e60cd19a604e3858763f1b00e3",
    "proof-real/Expand.lean": "933dadcb1e379e536cfeb07f51ae86fc9e2cce7492efdb3001a2e95046c42c75",
    "proof-real/PrimitiveLinear.lean": "b18cd39c0196d8143e14aee6caa45eee81140357a83b065efcbd7bc3cc0fc0a6",
    "proof-real/PrimitiveStats.lean": "ed7d4e0d3ae308a722fc5e2342874bfd8f92730f23302aba22b437329b04dc3e",
    "proof-real/PrimitiveOracle.lean": "3ec7ffe6647e20817f36de022f6c48ffc2ee0d4450c73513ed3ee4ffa82a2f10",
    "proof-real/WireLength.lean": "a8fcfc6b4e2123834a425ed19d8b26a599cf6b0675336cab34b5a196c7684b66",
    "proof-real/WireTotals.lean": "ca9b380502d914a9839c0d85ad4562db1f504d0c0cba177d1b536a289a231f04",
    "proof-real/PrimitiveSizes.lean": "0d01050f70082f90c4936f24e9ee3bd3dda63fde173d85f794142bf689077e16",
    "proof-real/SmallNorm.lean": "14ba95194e04308046a61582e6e4f4a436eb6011c6d7335821a0a2d9a15744a1",
    "proof-real/PrimitiveNorm.lean": "9f8a70fe6733b79a86843651308ad765b32ea5583b3b582a2e4f68db6731de72",
    "proof-real/SmallPhysical.lean": "90923f34ecfc2cda287f7293ace29adcd48b97225a0637f199034343fee7706a",
    "proof-real/ExportPrimitives.lean": "ce36c3ce5daa4c630a1317aef0f2ab0595d195d171ad79002fe14c96de77e00e",
    "proof-real/ExportAtan.lean": "6cc4aca14ff4d7605340b7faa90cf72759b390f4887c242779dd6f57ff8a2b1f",
    "proof-real/ParityTruth.lean": "330e90f2eac041c705edf484bce1fbd2b92d95a98ac4d211aaf5e18b1d556200",
    "proof-real/ParitySamples.lean": "2c46a0c6a1cd8c30444116edeb8ed05844d9d48f396e2e3272f152001b663b07",
    "proof-real/ParityCircuit.lean": "947f78419a73265b18bef77fc0fa10bae3df74c7c69c189245447b8ad43501e9",
    "proof-real/ParityCheck.lean": "152d0289830796ea792860a9f0e05a386deef52f9c44d05d03c9af7f0ebcf65f",
    "proof-real/ParityFaults.lean": "0c436e33d37bc3a4dc45278a077b41e3ab37838bc4612c1d45b1199ed0acc006",
    "proof-real/ParityCodes.lean": "e89dae250c79544c0aeb87f0fc7c027b01a7c0469a7a7416f672c004ae2d3cda",
    "proof-real/ParityData.lean": "46f724982b1e379a473c5eba363ba9b35be9e455f3c47b696b8152f6c35a3c51",
    "proof-real/ParityKernel.lean": "25baa5482107612a57214899f1c5dfce604853a75d9c00ca09fcf733d164c8e1",
    "proof-real/ParityCost.lean": "d230af1ad92138839d26b7f18121fea41ae9b44b1a1b4fd26ba7849fa28492bf",
    "proof-real/ParitySummary.lean": "36a410f81bb3a24ce99573a3acafa0fd6416c9e91e04aa2235c7330563c9d6e1",
    "proof-real/ParityAction.lean": "a5f1bd0f54e1090b75564d435df8e902fe09080c49d42c63aa4222fb3002e1ab",
    "proof-real/ParityRelease.lean": "0d3b0f9b210c6b1235cd2128eedb76d67e1111f5bfa6fbd3ddceb7c457f4a60d",
    "proof-real/ExportRewrites.lean": "6f3d285e303f73e1d0e083fc794dc596f8bcd2e6faf87283db17e3523a551f93",
    "proof-real/Normalize.lean": "fa15a9caf8b8f564130b7ecfa9bcfa4dd6be2103c464c1b809f986b1c9c26cbb",
    "proof-real/ExportNormalize.lean": "34848852ab89a77915761fb44dbee418190fe4803d194ea9d5403a4efe2536b2",
    "reference/Dynamic.lean": "62583c7d7493568b07e095e6b9d0fc177867fe3e9c3ac9c6a10be71d9bdd3536",
    "proof-real/lakefile.toml": "f7e743011e70ff76f67ea8e129585c0c0f68588cb4427475cad08f2efa200d7a",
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
    subprocess.run(
        [sys.executable, "-I", "-S", ROOT / "scripts/check_rewrites.py", "--source"], check=True
    )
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
            "WireSpec",
            "WireChannel",
            "WireResources",
            "PrimitiveSizes",
            "SmallPhysical",
            "PrimitiveNorm",
            "SmallNorm",
            "ParityRelease",
            "Normalize",
            "ParityFaults",
        ]
        names = [
            "Normalize.raw_exact",
            "Normalize.normalized",
            "Normalize.costs",
            "Parity.determine",
            "Parity.recover",
            "Parity.corresponds",
            "Parity.equivalent",
            "Parity.exact_action",
            "Parity.composition",
            "Parity.probes",
            "Parity.checked",
            "Parity.change_count",
            "Parity.interval_counts",
            "Parity.release_equivalence",
            "Parity.release_phase_counts",
            "Enclosures.atan_grid",
            "Enclosures.asin_grid",
            "CheckedAtan.signed_grid",
            "CheckedAtan.signed_arithmetic",
            "Wires.Flow.sound",
            "Wires.Flow.legal",
            "Wires.ripple_ok",
            "Wires.visit_ok",
            "WideAtan.both_lookups",
            "WideAtan.multiply_ok",
            "WideAtan.middle_ok",
            "WideAtan.mirror_ok",
            "WideAtan.circuit_correct",
            "WideAtan.decoded_error",
            "Branch.record",
            "WideAtan.coherent",
            "WideAtan.record_probability",
            "WideAtan.implements_arctangent",
            "WideAtan.injective",
            "WideAtan.normalized",
            "WideAtan.trace_out",
            "WideAtan.table_cost",
            "WideAtan.arithmetic_cost",
            "WideAtan.resources",
            "Physical.erase_step",
            "Physical.Ports.fold_slice",
            "Physical.Ports.lift_three",
            "Physical.column",
            "Physical.execute_sum",
            "Physical.all_valid",
            "Physical.charges",
            "WideAtan.primitive_valid",
            "WideAtan.primitive_arctangent",
            "WideAtan.primitive_on_basis",
            "WideAtan.primitive_superposition",
            "WideAtan.primitive_trace",
            "WideAtan.primitive_charges",
            "WideAtan.program_sizes",
            "WideAtan.primitive_resources",
            "Physical.verified_column",
            "Physical.verified_wave",
            "Physical.verified_trace",
            "Physical.small_lengths",
            "WideAtan.primitive_mass",
            "WideAtan.primitive_normalized",
            "Physical.verified_mass",
            "Physical.verified_normalized",
            "Physical.small_asin",
            "Physical.small_atan",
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
    if what == "real":
        subprocess.run(
            [sys.executable, "-I", "-S", ROOT / "scripts/check_wide_lean.py"], check=True
        )
        subprocess.run(
            [sys.executable, "-I", "-S", ROOT / "scripts/check_primitive_lean.py"], check=True
        )
        subprocess.run(
            [sys.executable, "-I", "-S", ROOT / "scripts/check_rewrites.py"], check=True
        )
        normalized = subprocess.check_output(
            [sys.executable, "-I", "-S", ROOT / "scripts/check_dynamic.py"], text=True
        )
        print("LEAN_NORMALIZATION", normalized.strip())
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
