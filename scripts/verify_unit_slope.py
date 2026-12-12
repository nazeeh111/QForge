"""Independently replay the slope-one sensitivity, traces, rankings and scores."""

import argparse
import json
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_runs import ROOT, SEED, inspect, members, package, records, specs, v

RESULTS = ROOT / "results"
METHOD = "unit-slope"
FIELDS = ("t", "gates", "logical_qubits", "depth")


def load_report():
    data = json.loads((RESULTS / "unit_slope.json").read_bytes(), object_pairs_hook=v.unique)
    v.need(data["seed"] == SEED and data["format"] == "qforge-unit-slope/1", "experiment identity")
    v.need(
        data["protocol_sha256"]
        == sha256((ROOT / "benchmarks/UNIT_SLOPE.md").read_bytes()).hexdigest(),
        "protocol digest",
    )
    cases = {k: s for k, s in specs(False).items() if not k.startswith("stress-")}
    expected = {(k, METHOD) for k in cases} | {(k, METHOD + "-fixed") for k in specs(True)}
    entries = {}
    for row in data["rows"]:
        case = row["case"]
        v.need(row["method"] == METHOD and row["regime"] in ("primary", "fixed"), "wrong method")
        key = (case, METHOD + ("-fixed" if row["regime"] == "fixed" else ""))
        v.need(key in expected and key not in entries, "unexpected or duplicate case")
        v.need(
            row["spec_sha256"] == v.digest(cases[case]) and row["status"] == "checked",
            "case mismatch",
        )
        entries[key] = row
    v.need(set(entries) == expected, "missing result")
    return cases, entries


def same_proposals(proposed, template, original):
    v.need(
        v.digest(template) == original["trace_sha256"] == proposed["source_sha256"], "wrong parent"
    )
    v.need(len(template["trials"]) == 48, "template length")
    for i, (ref, alt) in enumerate(zip(template["trials"], proposed["trials"], strict=True)):
        want = {k: v for k, v in ref.items() if k not in ("cost", "status", "reason")}
        got = {k: v for k, v in alt.items() if k not in ("cost", "status", "reason")}
        v.need(
            want["slope"] == 0 and v.canonical(got) == v.canonical(dict(want, slope=1, source=i)),
            "changed a second parameter",
        )


def same_lowering(case, base, lowered, k):
    for i, (before, after) in enumerate(zip(base["trials"], lowered["trials"], strict=True)):
        v.need(after["source"] == i, "slot mismatch")
        if "cost" not in before:
            v.need("cost" not in after and after["status"] == before["status"], "screen mismatch")
            continue
        a = before["cost"]
        excess = a["measurements"] - k
        if excess < 0:
            v.need(
                after["status"] == "insufficient erases" and "cost" not in after, "too few erases"
            )
            continue
        b = after["cost"]
        v.need(
            (b["t"], b["gates"], b["measurements"], b["feedforward"], b["logical_qubits"])
            == (a["t"] + 4 * excess, a["gates"] + 8 * excess, k, 2 * k, a["logical_qubits"]),
            f"lowering mismatch at {case} slot {i}",
        )


def pair_counts(pairs):
    def count(fields):
        a = Counter()
        for left, right in pairs:
            f = tuple(left["cost"][k] for k in fields)
            g = tuple(right["cost"][k] for k in fields)
            a["win" if f < g else "loss" if f > g else "tie"] += 1
        return {k: a[k] for k in ("win", "tie", "loss")}

    return dict(
        t=count(["t"]),
        score=count(FIELDS),
        t_saved=sum(y["cost"]["t"] - x["cost"]["t"] for x, y in pairs),
        same_circuit=sum(y["circuit_sha256"] == x["circuit_sha256"] for x, y in pairs),
    )


def replay(archive, cases, entries):
    direct, matched = records("heldout"), records("matched")
    pairs = {"primary": [], "fixed": [], "fixed_and_unitary": []}
    with (
        ZipFile(archive) as z,
        ZipFile(RESULTS / "heldout.zip") as primary,
        TemporaryDirectory(prefix="slope-", ignore_cleanup_errors=True) as scratch,
    ):
        v.need(sorted(z.namelist()) == sorted(members(entries)), "archive inventory")
        v.need(all(t.file_size < 12000000 for t in z.infolist()), "oversized member")
        root = Path(scratch)
        for m in members(entries):
            p = root / m
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(z.read(m))
        for (case, method), r in entries.items():
            s = cases[case]
            folder = root / case / method
            fixed = method.endswith("-fixed")
            parent = entries[case, METHOD] if fixed else None
            inspect(r, s, folder, parent)
            trace = v.load(folder / "search.json")
            if fixed:
                same_lowering(case, v.load(root / case / METHOD / "search.json"), trace, s["bits"])
            else:
                template = json.loads(
                    primary.read(f"{case}/template/search.json"), object_pairs_hook=v.unique
                )
                same_proposals(trace, template, direct[case, "template"])
                v.need(r["source_sha256"] == trace["source_sha256"], "parent digest")
            peers = matched if fixed else direct
            joint = peers[case, "joint"]
            origin = json.loads(
                primary.read(f"{case}/joint/search.json"), object_pairs_hook=v.unique
            )
            v.need(v.digest(origin) == direct[case, "joint"]["trace_sha256"], "joint trace")
            if fixed:
                v.need(joint["source_sha256"] == v.digest(origin), "lowered joint trace")
            v.need(origin["trials"][joint["selected"]]["slope"] == 1, "selected joint slope")
            group = (joint, r, peers[case, "template"])
            pairs[r["regime"]].append(group)
            if fixed or s["model"] == "unitary":
                pairs["fixed_and_unitary"].append(group)
    out = {}
    for name, group in pairs.items():
        out[name] = dict(
            joint_vs_unit_slope=pair_counts([(a, b) for a, b, _ in group]),
            unit_slope_vs_direct=pair_counts([(b, c) for _, b, c in group]),
        )
    out["archive_sha256"] = sha256(archive.read_bytes()).hexdigest()
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--pack", type=Path)
    p.add_argument("--archive", type=Path, default=RESULTS / "unit_slope.zip")
    p.add_argument("--compare", type=Path)
    args = p.parse_args()
    cases, entries = load_report()
    if args.pack:
        package(args.pack, args.archive, entries)
    result = replay(args.archive, cases, entries)
    if args.compare and result != v.load(args.compare):
        raise ValueError("sensitivity scores changed")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
