"""Reproduce the 25-bit arctangent layout and workspace experiments."""

import argparse
import json
import platform
from collections import Counter
from pathlib import Path
from time import perf_counter, process_time

from qforge import check, linear, lower, widecheck

ROOT = Path(__file__).resolve().parents[1]


def cases():
    spec = check.load(ROOT / "examples/atan25.json")
    # Offset bits, intercept fractional bits, slope precision, split,
    # allocated work, identity residual, sign fold, signed recoding.
    for name, flags in [
        ("split", (True, 50, False, False, False)),
        ("residual", (False, 50, True, False, False)),
        ("fold-split", (True, 50, False, True, False)),
        ("fold-residual", (False, 50, True, True, False)),
        ("recoded-split", (True, 50, False, True, True)),
    ]:
        yield name, spec, [(13, 3, 14, *flags)]
    yield "joint", spec, None
    yield "unitary", spec | {"model": "unitary"}, None
    for limit in (39, 40, 43, 50, 64):
        yield f"workspace-{limit}", spec | {"workspace": limit, "budget": 168}, None


def measure(name, s, proposals, out):
    for fn in [widecheck.angle, check.exact_block, lower.expand]:
        fn.cache_clear()
    t, cpu = perf_counter(), process_time()
    record = dict(
        case=name, spec=s, spec_sha256=check.digest(s), method="fixed" if proposals else "search"
    )
    try:
        result = linear.compile_to(s, out, proposals=proposals)
    except ValueError as exc:
        if "no certified segmented plan" not in str(exc):
            raise
        return dict(
            **record,
            status="exhausted",
            reason=str(exc),
            attempts=len(list(linear.plans(s))),
            seconds=perf_counter() - t,
            cpu_seconds=process_time() - cpu,
        )
    cert = check.load(out / "certificate.json")
    trace = check.load(out / "search.json")
    if name == "joint":
        for path in out.iterdir():
            if path.read_bytes() != (ROOT / "certificates/atan25" / path.name).read_bytes():
                raise ValueError("regeneration changed " + path.name)
    return dict(
        **record,
        status="checked",
        attempts=len(trace["trials"]),
        selected=trace["trials"][trace["selected"]],
        outcomes=dict(Counter(x["status"] for x in trace["trials"])),
        cost=result["resources"],
        error_bound=cert["error_bound"],
        synthesis_error=result["synthesis_error"],
        peak_bdd_nodes=result["peak_bdd_nodes"],
        arithmetic_stages=result["arithmetic_stages"],
        qasm_sha256=cert["qasm_sha256"],
        circuit_sha256=cert["circuit_sha256"],
        check_seconds=result["seconds"],
        seconds=perf_counter() - t,
        cpu_seconds=process_time() - cpu,
    )


def stable(row):
    return {k: v for k, v in row.items() if not k.endswith("seconds")}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--compare", type=Path)
    p.add_argument("--case", choices=[name for name, _, _ in cases()])
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=False)
    expected = {}
    if a.compare:
        expected = {r["case"]: stable(r) for r in json.loads(a.compare.read_text())["rows"]}
    rows = []
    for name, s, plans in cases():
        if a.case and name != a.case:
            continue
        row = measure(name, s, plans, a.out / name)
        if a.compare and stable(row) != expected[name]:
            raise ValueError("changed " + name)
        rows.append(row)
        with (a.out / "progress.jsonl").open("a") as f:
            print(json.dumps(row, sort_keys=True), file=f)
        print(name, row["status"], row.get("cost", {}).get("t"), flush=True)
    report = dict(
        format="qforge-segmented/1",
        host=dict(
            python=platform.python_version(), machine=platform.machine(), system=platform.system()
        ),
        rows=rows,
    )
    (a.out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
