"""Frozen comparison protocol. Run with python -m benchmarks.run."""

import argparse
import json
import platform
import re
from collections import Counter
from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
from time import perf_counter, process_time

from qforge import check, lower
from qforge.compiler import Exhausted, bound, certify, score, search, values

from .baselines import base_table, lookup_plans, qualtran, released

METHODS = ("released", "selectswap", "qualtran", "template", "joint")
ROOT = Path(__file__).resolve().parents[1]


def cases(seed):
    """Two functions, three held-out widths and both gate models."""
    if not re.fullmatch(r"[0-9a-f]{40}", seed):
        raise ValueError("expected full protocol revision")
    for name in ("asin", "atan"):
        for k in (5, 7, 8):
            h = sha256(f"{seed}/{name}/{k}".encode()).digest()
            eighths = [5, 6, 7, 9][h[0] % 4]
            for model in ("unitary", "adaptive"):
                yield (
                    f"{name}-{k}-{model}",
                    dict(
                        function=name,
                        bits=k,
                        domain=["-1", "1"],
                        tolerance=f"{eighths}/{8 << (k - 2)}",
                        workspace=3 * k,
                        model=model,
                        objective="t",
                        budget=48,
                    ),
                )
    for name, eps, work in [("asin", "1/1000", 15), ("atan", "3/32", 1)]:
        yield (
            f"stress-{name}",
            dict(
                function=name,
                bits=5,
                domain=["-1", "1"],
                tolerance=eps,
                workspace=work,
                model="adaptive",
                objective="t",
                budget=48,
            ),
        )


def selectswap(s, targets, config):
    """Tune the clean, two-bank selection method, including address layout."""
    from qforge.compiler import fit

    p, d, pol, order, bias = config
    k = s["bits"]
    addr = fit(s, targets, p, d, 0, bias)
    t = [addr.get(i >> d, 0) << p for i in range(1 << k)]
    perm = list(range(d)) + [d + j for j in order]
    transformed = [0] * len(t)
    flip = pol << d
    for i, v in enumerate(t):
        j = sum((((i ^ flip) >> old) & 1) << new for new, old in enumerate(perm))
        transformed[j] = v
    ir, _ = released(s, transformed, 1)
    toggles = [["x", k + j] for j in range(k) if flip >> j & 1]

    def wire(q):
        return k + perm[q - k] if k <= q < 2 * k else q

    ir["ops"] = toggles + [[g, *map(wire, ws)] for g, *ws in ir["ops"]] + toggles
    return ir, t


def external(s, method):
    target = values(s)
    if method == "released":
        configs = [()]

        def build(_):
            return released(s, base_table(s, target))
    else:
        configs = list(lookup_plans(s))

        def build(c):
            return (selectswap if method == "selectswap" else qualtran)(s, target, c)

    trials = []
    ranked = []
    for i, c in enumerate(configs):
        item = {"parameters": c}
        trials.append(item)
        try:
            ir, t = build(c)
        except ValueError as e:
            if str(e) not in ("accuracy", "workspace"):
                raise
            item.update(status=str(e))
            continue
        cost = lower.count(ir["qubits"], ir["ops"])
        item.update(status="estimated", cost=cost)
        ranked.append((score(s, cost), i))
    for _, i in sorted(ranked):
        ir, t = build(configs[i])
        try:
            data = certify(s, ir, t, bound(s, target, t), trials[i]["cost"])
        except check.Rejected as e:
            trials[i].update(status="rejected", reason=str(e))
            continue
        trials[i]["status"] = "checked"
        data["search.json"] = check.canonical(dict(selected=i, trials=trials, family=method))
        return data
    raise Exhausted(trials)


def evaluate(case, s, method, where):
    # Every timed candidate run starts with a cold checker and QROM cache.
    # Library import time is excluded and recorded separately.
    from .baselines import qualtran_block

    for fn in (check.trig, check.half_pi, check.exact_block, qualtran_block, lower.expand):
        fn.cache_clear()
    wall, cpu = perf_counter(), process_time()
    row = dict(case=case, method=method, spec_sha256=check.digest(s))
    try:
        data = search(s, method) if method in ("joint", "template") else external(s, method)
    except Exhausted as e:
        row.update(
            status="exhausted",
            attempts=len(e.attempts),
            outcomes=dict(Counter(x["status"] for x in e.attempts)),
            reasons=dict(Counter(x["reason"] for x in e.attempts if "reason" in x)),
            search_seconds=perf_counter() - wall,
            search_cpu_seconds=process_time() - cpu,
            trace_sha256=check.digest(e.attempts),
        )
        where.mkdir(parents=True, exist_ok=False)
        (where / "rejected.json").write_bytes(check.canonical(e.attempts))
        return row
    row.update(search_seconds=perf_counter() - wall, search_cpu_seconds=process_time() - cpu)
    where.mkdir(parents=True, exist_ok=False)
    for name, content in data.items():
        (where / name).write_bytes(content)
    for fn in (check.trig, check.half_pi, check.exact_block):
        fn.cache_clear()
    wall, cpu = perf_counter(), process_time()
    result = check.check(where, s)
    row.update(check_seconds=perf_counter() - wall, check_cpu_seconds=process_time() - cpu)
    log = check.load(where / "search.json")
    cert = check.load(where / "certificate.json")
    chosen = log["trials"][log["selected"]]
    outcomes = Counter(x["status"] for x in log["trials"])
    row.update(
        status="checked",
        attempts=len(log["trials"]),
        outcomes=dict(outcomes),
        reasons=dict(Counter(x["reason"] for x in log["trials"] if "reason" in x)),
        parameters={k: v for k, v in chosen.items() if k not in ("cost", "status")},
        selected=log["selected"],
        trace_sha256=check.digest(log),
        circuit_sha256=cert["circuit_sha256"],
        qasm_sha256=cert["qasm_sha256"],
        columns=result["columns"],
        error_bound=cert["error_bound"],
        cost=cert["resources"],
    )
    return row


def stable(row):
    return {k: v for k, v in row.items() if not k.endswith("seconds")}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=Path, default=ROOT / "benchmarks/seed.txt")
    p.add_argument("--out", type=Path, required=True, help="fresh results directory")
    p.add_argument(
        "--development", action="store_true", help="only the public development examples"
    )
    p.add_argument("--compare", type=Path, help="require all stable fields to match a prior report")
    p.add_argument("--case", help="only one named case, for targeted reproduction")
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=False)
    if a.development:
        seed = "development"
        specs = {
            name: check.load(ROOT / "examples" / (name + ".json")) | {"workspace": 18}
            for name in ("asin", "atan")
        }
    else:
        seed = a.seed.read_text().strip()
        specs = dict(cases(seed))
    if a.case:
        specs = {a.case: specs[a.case]}
    warm = perf_counter()
    from qualtran._version import __version__ as qt_version
    from qualtran.bloqs.arithmetic.addition import Add
    from qualtran.bloqs.data_loading.qrom import QROM

    if not QROM or not Add:
        raise RuntimeError("missing Qualtran")
    report = dict(
        format="qforge-bench/1",
        seed=seed,
        specs=specs,
        methods=METHODS,
        rows=[],
        host=dict(
            system=platform.system(),
            machine=platform.machine(),
            python=platform.python_version(),
            qualtran=qt_version,
            cirq=version("cirq-core"),
            numpy=version("numpy"),
        ),
        library_import_seconds=perf_counter() - warm,
    )
    expected = {}
    if a.compare:
        prior = json.loads(a.compare.read_text())
        if seed != prior["seed"] or (not a.case and specs != prior["specs"]):
            raise ValueError("protocol or specification drift")
        expected = {(row["case"], row["method"]): stable(row) for row in prior["rows"]}
    for name, spec in specs.items():
        print(name, flush=True)
        for method in METHODS:
            row = evaluate(name, spec, method, a.out / name / method)
            print(
                " ",
                method,
                row["status"],
                row["attempts"],
                row.get("cost", {}).get("t"),
                flush=True,
            )
            report["rows"].append(row)
            with (a.out / "progress.jsonl").open("a") as progress:
                progress.write(json.dumps(row, sort_keys=True) + "\n")
            if a.compare and json.loads(check.canonical(stable(row))) != expected[(name, method)]:
                raise ValueError("non-timing result changed: " + name + " " + method)
    (a.out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("verified", len(report["rows"]), "results")


if __name__ == "__main__":
    main()
