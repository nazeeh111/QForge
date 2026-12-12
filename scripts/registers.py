"""Draw the register-use matrix directly from the checked 25-bit gate list."""

import argparse
import json
from collections import Counter
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def render():
    bundle = ROOT / "certificates/atan25"
    raw = (bundle / "circuit.json").read_bytes()
    proof = json.loads((bundle / "certificate.json").read_bytes())
    if sha256(raw).hexdigest() != proof["circuit_sha256"] or not (
        proof["folded"] and proof["recoded"] and proof["residual"]
    ):
        raise ValueError("unexpected circuit or layout")
    body = json.loads(raw)
    cuts = [0, *body["ends"]]
    blocks = [
        ("Fold", 0, 1),
        ("Load", 1, 2),
        ("Multiply", 2, 18),
        ("Accumulate", 18, 19),
        ("Reverse", 19, 35),
        ("Erase", 35, 36),
        ("Add input", 36, 37),
        ("Unfold", 37, 38),
    ]
    groups = [
        ("Output", 0, 25),
        ("Input", 25, 50),
        ("Product", 50, 86),
        ("Slope", 86, 99),
        ("Carry", 99, 100),
    ]
    if len(cuts) != 39 or cuts[-1] != len(body["ops"]):
        raise ValueError("unexpected stage partition")
    values = []
    for title, begin, end in blocks:
        ops = body["ops"][cuts[begin] : cuts[end]]
        lines = {w for g in ops for w in g[1:]}
        counts = Counter(g[0] for g in ops)
        touched = [sum(a <= i < b for i in lines) for _, a, b in groups]
        t = 4 * (counts["and"] + counts["r0"] + counts["r1"]) + 7 * counts["ccx"]
        values.append((title, touched, t))
    total = sum(x[2] for x in values)
    if total != proof["resources"]["t"] or body["qubits"] != 100:
        raise ValueError("resource count")
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1120 414" role="img" aria-labelledby="title desc">',
        '<title id="title">Register reuse in the checked 25-bit arctangent</title>',
        '<desc id="desc">Each cell gives the number of distinct wires touched in one register during one stage. One hundred qubits and 16,472 T gates.</desc>',
        '<rect width="1120" height="414" fill="#fbf7f8" rx="12"/>',
        '<g font-family="DM Sans, Inter, -apple-system, Arial, sans-serif" style="font-variant-numeric:tabular-nums">',
    ]

    def text(x, y, label, sz=16, col="#19202b", weight=500, anchor="middle"):
        svg.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{sz}" font-weight="{weight}" fill="{col}">{label}</text>'
        )

    text(28, 39, "Register reuse in 25-bit arctangent", 23, "#151b28", 650, "start")
    text(1092, 38, f"100 logical qubits   ·   {total:,} T gates", 17, "#6b1d3e", 600, "end")
    text(
        28,
        70,
        "Each cell counts distinct wires touched during that stage. Darker cells use more of the register.",
        16,
        "#525966",
        400,
        "start",
    )
    text(28, 111, "Register", 16, "#495261", 500, "start")
    text(153, 111, "Size", 16, "#495261")
    for j, (name, first, last) in enumerate(groups):
        y = 143 + 42 * j
        text(28, y + 6, name, 17, "#232936", 600, "start")
        text(153, y + 6, last - first, 17, "#535967")
    svg.append('<path d="M28 340H1092" fill="none" stroke="#decfd4"/>')
    text(28, 378, "T + T†", 17, "#6b1d3e", 650, "start")
    for i, (name, series, t) in enumerate(values):
        x = 250 + 112 * i
        text(x, 111, name, 16, "#263240", 550)
        for j, v in enumerate(series):
            y = 143 + 42 * j
            _, a, b = groups[j]
            fill = ["#f2edef", "#fbebf1", "#f5dce6", "#f3ccdb", "#eeb6cd"][
                (4 * v + b - a - 1) // (b - a)
            ]
            svg.append(
                f'<rect x="{x - 53}" y="{y - 18}" width="106" height="36" fill="{fill}" rx="5"/>'
            )
            text(x, y + 6, str(v) if v else "–", 17, "#601a39" if v else "#686373", 600)
        text(x, 378, f"{t:,}", 18, "#6b1d3e", 650)
    return "\n".join(svg + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    data = render()
    path = ROOT / "docs/registers.svg"
    if args.check:
        if path.read_text() != data:
            raise SystemExit("register matrix changed")
    else:
        path.write_text(data)
