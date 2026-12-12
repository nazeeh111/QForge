"""Package or independently replay saved benchmark winners and rejection logs.

Uses the standard library and the circuit checker. Qualtran and the optimizer
are only needed to reproduce proposal generation. Timings are observations.
"""

import argparse
import json
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qforge import check as v

SEED = "6aa18b2ac146630ec86b75b867d027bf2b75522d"
METHODS = ["released", "selectswap", "qualtran", "template", "joint"]
FILES = ("certificate.json", "circuit.json", "circuit.qasm", "search.json", "spec.json")


def specs(matched):
    result = {}
    for func in ("asin", "atan"):
        for bits in (5, 7, 8):
            code = sha256(f"{SEED}/{func}/{bits}".encode("ascii")).digest()[0]
            tol = str([5, 6, 7, 9][code & 3]) + "/" + str(8 * 2 ** (bits - 2))
            for model in ["adaptive"] if matched else ["unitary", "adaptive"]:
                result[f"{func}-{bits}-{model}"] = dict(
                    function=func,
                    bits=bits,
                    tolerance=tol,
                    workspace=3 * bits,
                    model=model,
                    objective="t",
                    budget=48,
                    domain=["-1", "1"],
                )
        if not matched:
            result["stress-" + func] = dict(
                function=func,
                bits=5,
                tolerance="1/1000" if func == "asin" else "3/32",
                workspace=15 if func == "asin" else 1,
                model="adaptive",
                objective="t",
                budget=48,
                domain=["-1", "1"],
            )
    return result


def records(name):
    matched = name == "matched"
    report = json.loads(
        (ROOT / "results" / (name + ".json")).read_bytes(), object_pairs_hook=v.unique
    )
    if name == "segmented":
        names = [
            "split",
            "residual",
            "fold-split",
            "fold-residual",
            "recoded-split",
            "joint",
            "unitary",
            "workspace-39",
            "workspace-40",
            "workspace-43",
            "workspace-50",
            "workspace-64",
        ]
        v.need([r["case"] for r in report["rows"]] == names, "unknown segmented cases")
        v.need(all(r["status"] == "checked" for r in report["rows"]), "unexpected search failure")
        return {(r["case"], ""): r for r in report["rows"]}
    expected = specs(matched)
    v.need(
        report["seed"] == SEED
        and report["methods"] == METHODS
        and v.canonical(report["specs"]) == v.canonical(expected),
        "protocol mismatch",
    )
    entries = {}
    for row in report["rows"]:
        key = (row["case"], row["method"])
        v.need(
            key not in entries and key[0] in expected and key[1] in METHODS, "unexpected comparison"
        )
        v.need(row["status"] in ("checked", "exhausted"), "status")
        v.need(row["spec_sha256"] == v.digest(expected[key[0]]), "spec digest")
        entries[key] = row
    v.need(len(entries) == len(METHODS) * len(expected), "missing measurement")
    return entries


def members(entries):
    for (case, method), row in entries.items():
        files = FILES if row["status"] == "checked" else ("rejected.json",)
        for name in files:
            yield str(Path(case) / method / name)


def package(folder, path, entries):
    with ZipFile(path, "x") as archive:
        for name in sorted(members(entries)):
            file = folder / name
            v.need(file.resolve() == folder.resolve() / name and file.is_file(), "foreign file")
            it = ZipInfo(name)
            it.external_attr = 0o100644 << 16
            archive.writestr(it, file.read_bytes(), compress_type=ZIP_DEFLATED)


def inspect(row, s, folder, base):
    accepted = row["status"] == "checked"
    trace = v.load(folder / ("search.json" if accepted else "rejected.json"))
    v.need(v.digest(trace) == row["trace_sha256"], "trace changed")
    trials = trace["trials"] if accepted else trace
    v.need(len(trials) == row["attempts"] == (1 if row["method"] == "released" else 48), "budget")
    v.need(dict(Counter(t["status"] for t in trials)) == row["outcomes"], "outcomes")
    v.need(
        dict(Counter(t["reason"] for t in trials if "reason" in t)) == row["reasons"],
        "proof failures",
    )
    if not accepted:
        v.need(
            all(t["status"] in ("accuracy", "workspace", "rejected") for t in trials)
            and not any(k in row for k in ("cost", "circuit_sha256", "qasm_sha256")),
            "unsupported exhaustion",
        )
        return
    winner = trace["selected"]
    v.need(winner == row["selected"] and trace["family"] == row["method"], "winner binding")
    v.need(
        [i for i, t in enumerate(trials) if t["status"] == "checked"] == [winner], "selected status"
    )

    def rank(i):
        return tuple(trials[i]["cost"][k] for k in ("t", "gates", "logical_qubits", "depth")) + (i,)

    v.need(
        all(rank(winner) <= rank(i) for i, t in enumerate(trials) if t["status"] == "estimated"),
        "cheaper untested proposal",
    )
    if base is not None:
        v.need(
            row["source_sha256"] == trace["source_sha256"] == base["trace_sha256"],
            "unmatched source",
        )
        v.need(all(t["source"] == i for i, t in enumerate(trials)), "proposal order")
    result = v.check(folder, s)
    c = v.load(folder / "certificate.json")
    for k in ("circuit_sha256", "qasm_sha256", "error_bound"):
        v.need(c[k] == row[k], "row digest or bound")
    v.need(result["columns"] == row["columns"], "basis coverage")
    costs = result["resources"]
    v.need(
        v.canonical(costs) == v.canonical(row["cost"]) == v.canonical(trials[winner]["cost"]),
        "unbound resources",
    )
    if base is not None:
        v.need(
            costs["measurements"] == s["bits"] and costs["feedforward"] == 2 * s["bits"],
            "different control budget",
        )


def wide(row, folder):
    name = row["case"]
    spec = v.load(ROOT / "examples/atan25.json")
    if name == "unitary":
        spec["model"] = "unitary"
    if name.startswith("workspace-"):
        spec.update(workspace=int(name.split("-")[1]), budget=168)
    v.need(
        v.canonical(row["spec"]) == v.canonical(spec) and row["spec_sha256"] == v.digest(spec),
        "wrong wide experiment",
    )
    trace = v.load(folder / "search.json")
    trials = trace["trials"]
    chosen = trials[trace["selected"]]
    v.need(
        row["attempts"] == len(trials) == (1 if row["method"] == "fixed" else spec["budget"]),
        "proposal cap",
    )
    v.need(dict(Counter(t["status"] for t in trials)) == row["outcomes"], "trial summary")
    v.need(v.canonical(row["selected"]) == v.canonical(chosen), "wide layout drift")
    result = v.check(folder, spec)
    c = v.load(folder / "certificate.json")
    for key in (
        "offset_bits",
        "intercept_bits",
        "guard_bits",
        "residual",
        "split",
        "recoded",
        "folded",
    ):
        v.need(v.canonical(c[key]) == v.canonical(chosen[key]), "wide plan mismatch")
    for key in ("error_bound", "qasm_sha256", "circuit_sha256", "synthesis_error"):
        v.need(c[key] == row[key], "wrong wide digest")
    v.need(v.canonical(result["resources"]) == v.canonical(row["cost"]), "wrong wide resources")
    v.need(result["resources"]["logical_qubits"] == 50 + chosen["workspace"], "wrong allocation")
    for key in ("peak_bdd_nodes", "arithmetic_stages"):
        v.need(result[key] == row[key], "changed proof statistics")


def replay(name, path, entries):
    base = records("heldout") if name == "matched" else {}
    external = specs(name == "matched")
    with (
        ZipFile(path) as archive,
        TemporaryDirectory(prefix="qforge-cases-", ignore_cleanup_errors=True) as t,
    ):
        v.need(sorted(archive.namelist()) == sorted(members(entries)), "archive inventory")
        v.need(all(f.file_size < 12_000_000 for f in archive.infolist()), "oversized file")
        root = Path(t)
        for rel in members(entries):
            file = root / rel
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(archive.read(rel))
        for key, row in entries.items():
            if name == "segmented":
                wide(row, root / key[0])
            else:
                inspect(row, external[key[0]], root / key[0] / key[1], base.get(key))
    print(
        name,
        dict(Counter(r["status"] for r in entries.values())),
        sha256(path.read_bytes()).hexdigest(),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("name", choices=("matched", "heldout", "segmented"))
    p.add_argument("--pack", type=Path, help="build a new archive from the given raw run first")
    p.add_argument("--archive", type=Path)
    args = p.parse_args()
    path = args.archive or ROOT / "results" / (args.name + ".zip")
    entries = records(args.name)
    if args.pack:
        package(args.pack, path, entries)
    replay(args.name, path, entries)
