"""Reweight recorded wire dependencies under explicit hypothetical latencies.

There is no hardware calibration, layout, factory placement or noise budget.
The reported values are lower bounds within the specified scheduling model.
"""

import argparse
import json
import re
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ASSUMPTIONS = dict(
    single_gate_ticks=1,
    measurement_ticks=10,
    decision_ticks=2,
    factory_periods=[4, 16, 64],
    initial_states=0,
    tick_duration_us=1,
    wiring="all-to-all",
    branch="all corrections",
)


def run(name, filename, entry):
    directory = ROOT / "certificates" / name
    c = json.loads((directory / "certificate.json").read_text())
    cost = c[entry]
    data = (directory / filename).read_bytes()
    digest = sha256(data).hexdigest()
    if digest != cost.get("qasm_sha256", c.get("qasm_sha256")):
        raise ValueError("assembly differs from checked artifact")
    n = cost["logical_qubits"]
    clocks = [[0] * (n + 1) for _ in range(3)]
    total = t = meas = ff = 0
    for line in data.decode("ascii").splitlines():
        if line.startswith(("OPENQASM ", "include ", "qubit[", "bit[", "//")):
            continue
        wires = list(map(int, re.findall(r"q\[([0-9]+)\]", line)))
        measurement = line.startswith("m[")
        control = line.startswith("if ")
        magic = line.startswith(("t ", "tdg "))
        if not wires or max(wires) >= n:
            raise ValueError("bad operation")
        if measurement or control:
            wires.append(n)
        total += 1
        t += int(magic)
        meas += int(measurement)
        ff += int(control)
        ticks = (
            ASSUMPTIONS["measurement_ticks"] + ASSUMPTIONS["decision_ticks"]
            if measurement
            else ASSUMPTIONS["single_gate_ticks"]
        )
        for when, weight in zip(clocks, (1, int(magic), ticks)):
            finish = max(when[i] for i in wires) + weight
            for i in wires:
                when[i] = finish
    depth, tdepth, weighted = map(max, clocks)
    actual = dict(gates=total, t=t, depth=depth, t_depth=tdepth, measurements=meas, feedforward=ff)
    if any(cost[k] != v for k, v in actual.items()):
        raise ValueError("resource mismatch")
    return dict(
        circuit=name,
        variant=entry,
        qasm_sha256=digest,
        **actual,
        weighted_depth=weighted,
        lower_bound_ticks={
            str(period): max(weighted, t * period) for period in ASSUMPTIONS["factory_periods"]
        },
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compare", type=Path)
    args = p.parse_args()
    rows = [run("asin25", "baseline.qasm", "baseline")]
    rows += [
        run(name, "circuit.qasm", "resources") for name in ("asin25", "atan25", "asin", "atan")
    ]
    report = dict(assumptions=ASSUMPTIONS, rows=rows)
    if args.compare and json.loads(args.compare.read_text()) != report:
        raise ValueError("latency experiment changed")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
