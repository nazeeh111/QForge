"""Typeset the numerical rows from the run records. No LaTeX table edits by hand."""

import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def report(name):
    return json.loads((ROOT / "results" / (name + ".json")).read_bytes())


def table_command(name, rows):
    rendered = [" & ".join(f"{v:,}" if type(v) is int else v for v in row) + r" \\" for row in rows]
    return "\\newcommand{\\" + name + "}{%\n" + "\n".join(rendered) + "\n}\n"


def tables():
    small, wide = report("heldout"), report("segmented")
    names = ["Fallback", "SelectSwap", "Qualtran", "Template", "Joint"]
    primary = [r for r in small["rows"] if not r["case"].startswith("stress-")]
    if len(primary) != 60 or any(r["status"] != "checked" for r in primary):
        raise ValueError("unexpected held-out result")
    time = []
    for method, title in zip(small["methods"], names):
        group = [r for r in primary if r["method"] == method]
        time.append(
            [
                title,
                sum(r["attempts"] for r in group),
                sum(r["outcomes"].get("accuracy", 0) for r in group),
            ]
            + [
                f"{sum(r[k] for r in group):.2f}"
                for k in (
                    "search_cpu_seconds",
                    "search_seconds",
                    "check_cpu_seconds",
                    "check_seconds",
                )
            ]
        )
    comparison = []
    for i in range(0, len(primary), 5):
        block = primary[i : i + 5]
        if [r["method"] for r in block] != small["methods"] or len(
            {r["spec_sha256"] for r in block}
        ) != 1:
            raise ValueError("unmatched rows")
        spec = small["specs"][block[0]["case"]]
        eps = spec["tolerance"].split("/")[0] + "/8"
        joint = block[-1]["cost"]
        comparison.append(
            [
                {"asin": r"$\asin$", "atan": r"$\atan$"}[spec["function"]],
                spec["bits"],
                eps,
                "A" if spec["model"] == "adaptive" else "U",
            ]
            + [r["cost"]["t"] for r in block]
            + [joint[x] for x in ["logical_qubits", "gates", "depth", "measurements"]]
        )
    matched = report("matched")
    controls = []
    for i in range(0, 30, 5):
        block = matched["rows"][i : i + 5]
        spec = matched["specs"][block[0]["case"]]
        k = spec["bits"]
        if (
            [r["method"] for r in block] != small["methods"]
            or len({r["spec_sha256"] for r in block}) != 1
            or any(
                (r["cost"]["measurements"], r["cost"]["feedforward"]) != (k, 2 * k) for r in block
            )
        ):
            raise ValueError("mismatched adaptive control experiment")
        joint = block[-1]["cost"]
        controls.append(
            [{"asin": r"$\asin$", "atan": r"$\atan$"}[spec["function"]], k, k, 2 * k]
            + [r["cost"]["t"] for r in block]
            + [joint[x] for x in ["logical_qubits", "gates", "depth"]]
        )
    layouts = []
    labels = [
        "Split",
        "Residual",
        "Folded split",
        "Folded residual",
        "Recoded split",
        "Recoded residual",
        "Unitary residual",
    ]
    for name, r in zip(labels, wide["rows"][:7]):
        c = r["cost"]
        layouts.append(
            [name]
            + [c[k] for k in ("t", "gates", "depth", "t_depth", "measurements", "feedforward")]
            + [f"{r['check_seconds']:.1f}"]
        )
    workspace = []
    for row in wide["rows"][7:]:
        s = row["selected"]
        c = row["cost"]
        workspace.append(
            [
                s["workspace"],
                c["logical_qubits"],
                "Split" if s["split"] else "Residual",
                f"{s['offset_bits']}, {s['intercept_bits']}, {s['guard_bits']}",
                c["t"],
                c["gates"],
                c["depth"],
                c["measurements"],
            ]
        )
    if len(layouts) != 7 or len(workspace) != 5:
        raise ValueError("incomplete high-precision experiment")
    ablation = report("asin_ablation")
    release = []
    for key, title in (
        ("literal", "Literal"),
        ("affine+parity", "Fixed controls"),
        ("affine+parity+correction", "Rewritten"),
    ):
        r = ablation[key]
        release.append(
            [title]
            + [
                r[k]
                for k in (
                    "logical_qubits",
                    "t",
                    "gates",
                    "depth",
                    "t_depth",
                    "measurements",
                    "feedforward",
                )
            ]
        )
    timing = report("latency")
    estimates = [
        [name, r["weighted_depth"], *[r["lower_bound_ticks"][str(k)] for k in [4, 16, 64]]]
        for name, r in zip(
            ["Arcsine, literal", "Arcsine, rewritten", "Arctangent, recoded"], timing["rows"]
        )
    ]
    return (
        table_command("ReleaseRows", release)
        + table_command("LayoutRows", layouts)
        + table_command("WidthRows", workspace)
        + table_command("ComparisonRows", comparison)
        + table_command("TimingRows", time)
        + table_command("ControlRows", controls)
        + table_command("LatencyRows", estimates)
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    text = tables()
    path = ROOT / "paper/tables.tex"
    if args.check:
        if path.read_text() != text:
            raise SystemExit("paper table drift")
    else:
        path.write_text(text)
