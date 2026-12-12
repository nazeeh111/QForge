"""Refit all 48 frozen direct-template designs at slope +1. See UNIT_SLOPE.md."""

import argparse
import json
import platform
from collections import Counter
from hashlib import sha256
from pathlib import Path
from time import perf_counter, process_time
from zipfile import ZipFile

from qforge import check, compiler, lower

from . import matched
from .run import ROOT, stable

METHOD = "unit-slope"


def run(s, base, stream, where):
    trace = json.loads(stream, object_pairs_hook=check.unique)
    if (
        check.digest(trace) != base["trace_sha256"]
        or check.digest(s) != base["spec_sha256"]
        or trace["family"] != "template"
        or len(trace["trials"]) != s["budget"]
        or s["budget"] != 48
    ):
        raise ValueError("different template trace")
    for fn in [lower.expand, check.exact_block, check.trig, check.half_pi]:
        fn.cache_clear()
    wall, cpu = perf_counter(), process_time()
    target = compiler.values(s)
    ranked, trials = [], []
    for i, direct in enumerate(trace["trials"]):
        trial = {k: v for k, v in direct.items() if k not in ("cost", "status", "reason")}
        if trial["slope"] != 0:
            raise ValueError("original proposal was not direct")
        trial.update(slope=1, source=i)
        trials.append(trial)
        try:
            ir, table = matched.restore(s, METHOD, target, trial)
        except ValueError as e:
            trial["status"] = str(e)
            continue
        cost = lower.count(ir["qubits"], ir["ops"])
        trial.update(status="estimated", cost=cost)
        ranked.append((compiler.score(s, cost), i, ir, table))
    where.mkdir(exist_ok=False, parents=True)
    row = dict(
        case=base["case"],
        method=METHOD,
        spec_sha256=check.digest(s),
        source_sha256=base["trace_sha256"],
        attempts=len(trials),
    )
    for _, i, ir, table in sorted(ranked):
        try:
            files = compiler.certify(
                s, ir, table, compiler.bound(s, target, table), trials[i]["cost"]
            )
        except check.Rejected as e:
            trials[i].update(status="rejected", reason=str(e))
            continue
        trials[i]["status"] = "checked"
        break
    else:
        (where / "rejected.json").write_bytes(check.canonical(trials))
        raise ValueError(f"no certified unit-slope plan for {base['case']}")
    row.update(search_seconds=perf_counter() - wall, search_cpu_seconds=process_time() - cpu)
    out = dict(family=METHOD, selected=i, trials=trials, source_sha256=base["trace_sha256"])
    files["search.json"] = check.canonical(out)
    for k, v in files.items():
        (where / k).write_bytes(v)
    for fn in [check.exact_block, check.trig, check.half_pi]:
        fn.cache_clear()
    wall, cpu = perf_counter(), process_time()
    result = check.check(where, s)
    row.update(check_seconds=perf_counter() - wall, check_cpu_seconds=process_time() - cpu)
    cert = check.load(where / "certificate.json")
    row.update(
        status="checked",
        outcomes=dict(Counter(t["status"] for t in trials)),
        reasons=dict(Counter(t["reason"] for t in trials if "reason" in t)),
        selected=i,
        trace_sha256=check.digest(out),
        circuit_sha256=cert["circuit_sha256"],
        qasm_sha256=cert["qasm_sha256"],
        columns=result["columns"],
        error_bound=result["error_bound"],
        cost=result["resources"],
    )
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--compare", type=Path)
    args = p.parse_args()
    args.out.mkdir(exist_ok=False, parents=True)
    base = json.loads((ROOT / "results/heldout.json").read_bytes(), object_pairs_hook=check.unique)
    rows = []
    with ZipFile(ROOT / "results/heldout.zip") as z:
        for b in base["rows"]:
            if b["method"] != "template" or b["case"].startswith("stress-"):
                continue
            case = b["case"]
            s = base["specs"][case]
            row = run(s, b, z.read(f"{case}/template/search.json"), args.out / case / METHOD)
            rows.append(dict(row, regime="primary"))
            print(case, row["cost"]["t"], flush=True)
            if s["model"] == "adaptive":
                fixed = matched.run(s, row, args.out, args.out / case / (METHOD + "-fixed"))
                rows.append(dict(fixed, regime="fixed"))
                print(case, "fixed", fixed["cost"]["t"], flush=True)
    report = dict(
        format="qforge-unit-slope/1",
        seed=base["seed"],
        protocol_sha256=sha256((ROOT / "benchmarks/UNIT_SLOPE.md").read_bytes()).hexdigest(),
        rows=rows,
        host=dict(
            python=platform.python_version(), system=platform.system(), machine=platform.machine()
        ),
    )
    if len(rows) != 18:
        raise ValueError("incomplete case set")
    if args.compare:
        original = json.loads(args.compare.read_bytes(), object_pairs_hook=check.unique)
        for key in ("format", "seed", "protocol_sha256"):
            if report[key] != original[key]:
                raise ValueError("different protocol")
        if list(map(stable, rows)) != list(map(stable, original["rows"])):
            raise ValueError("non-timing result drift")
    (args.out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
