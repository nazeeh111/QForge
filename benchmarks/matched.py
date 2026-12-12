"""Post-hoc exact control-count sensitivity on the frozen proposal lists.

This is a different circuit model for the same 6 held-out adaptive specs.
Require exactly k measurements and 2k correction instructions. Proposals
with too few erasable targets are ineligible. Convert excess erases into
unitary relative-phase inverses, rebuild exact scores, then re-certify.
"""

import argparse
import json
import platform
from collections import Counter
from pathlib import Path
from time import perf_counter, process_time

from qforge import check, compiler, lower
from qforge.circuit import synthesize

from .baselines import base_table, qualtran, qualtran_block, released
from .run import ROOT, selectswap, stable


def change(ops, budget):
    result = []
    m = 0
    for name, *w in ops:
        if name == "unand":
            if m >= budget:
                name = "r1"
            m += 1
        result.append([name, *w])
    if m < budget:
        raise ValueError("insufficient erases")
    return result


def restore(s, method, targets, t):
    if method == "released":
        return released(s, base_table(s, targets))
    if method in ("selectswap", "qualtran"):
        fn = selectswap if method == "selectswap" else qualtran
        return fn(s, targets, t["parameters"])
    p, d, pol = t["precision_drop"], t["address_drop"], t["polarity"]
    addr = compiler.fit(s, targets, p, d, t["slope"], t["rounding"], pol)
    conf = (p, d, pol, t["lookup"], tuple(t["order"]), t["share"], t["slope"], t["adder"])
    return synthesize(s, conf, addr)


def run(s, primary, source, where):
    method, case = primary["method"], primary["case"]
    trace = check.load(source / case / method / "search.json")
    if check.digest(trace) != primary["trace_sha256"] or check.digest(s) != primary["spec_sha256"]:
        raise ValueError("wrong frozen trace")
    if len(trace["trials"]) != primary["attempts"]:
        raise ValueError("attempt count mismatch")
    for fn in [qualtran_block, lower.expand, check.exact_block, check.trig, check.half_pi]:
        fn.cache_clear()
    wall, cpu = perf_counter(), process_time()
    k = s["bits"]
    target = compiler.values(s)
    ranked = []
    trials = []
    for i, original in enumerate(trace["trials"]):
        trial = dict(source=i)
        trials.append(trial)
        if "cost" not in original:
            trial.update(status=original["status"])
            continue
        if original["cost"]["measurements"] < k:
            trial.update(status="insufficient erases")
            continue
        ir, table = restore(s, method, target, original)
        if lower.count(ir["qubits"], ir["ops"]) != original["cost"]:
            raise ValueError(f"restoration drift at {case}/{method}/{i}")
        ir["ops"] = change(ir["ops"], k)
        cost = lower.count(ir["qubits"], ir["ops"])
        if cost["measurements"] != k or cost["feedforward"] != 2 * k:
            raise ValueError("measurement normalization")
        trial.update(cost=cost, status="estimated")
        ranked.append((compiler.score(s, cost), i, ir, table))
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
        raise ValueError(f"no certifiable {case}/{method} in constrained control model")
    search_time = dict(
        search_seconds=perf_counter() - wall, search_cpu_seconds=process_time() - cpu
    )
    out = dict(family=method, selected=i, trials=trials, source_sha256=primary["trace_sha256"])
    files["search.json"] = check.canonical(out)
    where.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        (where / name).write_bytes(data)
    for fn in (check.exact_block, check.trig, check.half_pi):
        fn.cache_clear()
    wall, cpu = perf_counter(), process_time()
    result = check.check(where, s)
    measured = dict(check_seconds=perf_counter() - wall, check_cpu_seconds=process_time() - cpu)
    cert = check.load(where / "certificate.json")
    return dict(
        case=case,
        method=method,
        status="checked",
        spec_sha256=check.digest(s),
        attempts=len(trials),
        outcomes=dict(Counter(t["status"] for t in trials)),
        reasons=dict(Counter(t["reason"] for t in trials if "reason" in t)),
        selected=i,
        trace_sha256=check.digest(out),
        source_sha256=primary["trace_sha256"],
        circuit_sha256=cert["circuit_sha256"],
        qasm_sha256=cert["qasm_sha256"],
        columns=result["columns"],
        error_bound=result["error_bound"],
        cost=result["resources"],
        **search_time,
        **measured,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path, help="results directory from benchmarks.run")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--compare", type=Path)
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    original = json.loads((ROOT / "results/heldout.json").read_text())
    specs = {name: s for name, s in original["specs"].items() if name.endswith("-adaptive")}
    rows = []
    for primary in original["rows"]:
        case, method = primary["case"], primary["method"]
        if case not in specs:
            continue
        row = run(specs[case], primary, args.source, args.out / case / method)
        rows.append(row)
        print(case, method, row["cost"]["t"], row["cost"]["measurements"], flush=True)
        with (args.out / "progress.jsonl").open("a") as f:
            print(json.dumps(row, sort_keys=True), file=f)
    report = dict(
        format="qforge-exact-controls/1",
        seed=original["seed"],
        methods=original["methods"],
        specs=specs,
        rows=rows,
        host=dict(
            python=platform.python_version(), system=platform.system(), machine=platform.machine()
        ),
    )
    if args.compare and list(map(stable, rows)) != list(
        map(stable, json.loads(args.compare.read_text())["rows"])
    ):
        raise ValueError("non-timing result drift")
    (args.out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
