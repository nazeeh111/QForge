"""Recalculate paper comparisons directly from the bundled evidence."""

import argparse
import json
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"


def require(test, reason):
    if not test:
        raise ValueError(reason)


def read(name):
    return json.loads((RESULTS / (name + ".json")).read_bytes())


def record(xs):
    return {key: xs.count(key) for key in ("win", "tie", "loss")}


def difference(rows, fields):
    def score(m):
        return tuple(costs[m][key] for key in fields)

    answers = []
    for costs in rows:
        a, b = score("joint"), score("template")
        answers.append("win" if a < b else "tie" if a == b else "loss")
    return record(answers)


def outcomes():
    groups = {}
    for run in ("heldout", "matched"):
        for r in read(run)["rows"]:
            if r["case"].startswith("stress-"):
                continue
            case = r["case"]
            name = case.replace("-adaptive", "-fixed") if run == "matched" else case
            method = r["method"]
            groups.setdefault(name, {})[method] = r["cost"]
            k = int(name.split("-")[1])
            if method == "selectswap":
                base = 4 * ((1 << k) + 3 * k - 5)
                expected = base * 2 if name.endswith("-unitary") else base
                if run == "matched":
                    expected = base * 2 - 4 * k
                require(expected == r["cost"]["t"], "SelectSwap count")

    def subset(*labels):
        return [v for k, v in groups.items() if k.split("-")[-1] in labels]

    primary = subset("unitary", "adaptive")
    require(len(primary) == 12 and len(subset("fixed")) == 6, "case count")

    def saved(cases):
        return sum(row["template"]["t"] - row["joint"]["t"] for row in cases)

    def normalized():
        hits = 0
        for case, r in groups.items():
            if case.endswith("-fixed"):
                k = int(case.split("-")[1])
                for name, c in r.items():
                    u = groups[case.replace("-fixed", "-unitary")][name]
                    hits += int(c["t"] == u["t"] - 4 * k)
        return hits

    keys = ["t", "gates", "logical_qubits", "depth"]
    return dict(
        primary_t=difference(primary, ["t"]),
        primary_score=difference(primary, keys),
        adaptive_t=difference(subset("adaptive"), ["t"]),
        fixed_controls_t=difference(subset("fixed"), ["t"]),
        fixed_and_unitary=difference(subset("fixed", "unitary"), keys),
        primary_delta=saved(primary),
        fixed_and_unitary_delta=saved(subset("fixed", "unitary")),
        fixed_and_unitary_atan7_delta=saved([groups["atan-7-fixed"], groups["atan-7-unitary"]]),
        fixed_equal_to_unitary_minus_4k=normalized(),
    )


def rounded_increments():
    with ZipFile(RESULTS / "segmented.zip") as z:
        entries = {}
        for key in ("split", "fold-residual", "joint"):
            c = json.loads(z.read(key + "/certificate.json"))
            require(
                (c["offset_bits"], c["intercept_bits"], c["guard_bits"]) == (13, 3, 14), "widths"
            )
            require(c["qasm_sha256"] == sha256(z.read(key + "/circuit.qasm")).hexdigest(), "export")
            entries[key] = c
    first, second = entries["fold-residual"], entries["joint"]
    for k in ("spec_sha256", "folded", "coefficients", "error_bound", "split", "residual"):
        require(first[k] == second[k], k)
    for k in ("measurements", "feedforward", "logical_qubits"):
        require(first["resources"][k] == second["resources"][k], k)
    require(not first["recoded"] and second["recoded"], "ablation order")
    require(not entries["split"]["folded"] and first["folded"], "sign handling")
    full = entries["split"]["coefficients"]
    folded = second["coefficients"]
    require(full[: len(folded)] == folded, "positive rows differ")
    # Compare every negative input by pairing an ascending negative bin
    # with the descending positive bin, including their exact boundaries.
    diffs = 0
    worst = 0
    example = None
    for j in range(1024):
        c, b = full[-j - 1]
        c = c - 2**28 if c >= 2**27 else c
        p, s = folded[j]
        top = folded[j + 1][0]
        for off in range(8192):
            v = (j + 1) * 8192 - off
            left = (2048 * c + off * b) // 16384
            right = -(top // 8) if off == 0 else -((2048 * p + (8192 - off) * s) // 16384)
            if left != right:
                diffs += 1
                worst = max(worst, abs(left - right))
                if v == 3252224:
                    example = dict(input=-v, unfolded=left, folded=right)
    return dict(
        negative_codes=2**23,
        changed=diffs,
        max_change_in_code_units=worst,
        example=example,
        same_folded_coefficients=True,
        matched_t_counts=[c["resources"]["t"] for c in (first, second)],
    )


def leaves():
    text = (ROOT / "certificates/asin25/grid.txt").read_text().splitlines()
    rows = [tuple(int(x) for x in line.split()) for line in text[512:]]
    groups = [x[2:] for x in rows]
    runs = 1 + sum(x != y for x, y in zip(groups, groups[1:]))
    require(
        rows[0][0] == 0
        and rows[-1][1] == 2**23
        and all(a[1] == b[0] for a, b in zip(rows, rows[1:])),
        "coverage",
    )
    require(len(rows) == 1064 and len(set(groups)) == runs == 440, "leaf split")
    return dict(
        proof_records=len(groups), contiguous_parameter_runs=runs, unique_groups=len(set(groups))
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compare", type=Path)
    args = p.parse_args()
    obj = dict(heldout=outcomes(), arcsine=leaves(), arctangent=rounded_increments())
    if args.compare:
        require(obj == json.loads(args.compare.read_bytes()), "claim changed")
    print(json.dumps(obj, indent=2))
