"""Build the offline, one-file viewer exclusively from project evidence."""

import argparse
import base64
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UI = ROOT / "viewer"


def load(path):
    return json.loads((ROOT / path).read_bytes())


def render(wide):
    store = {
        "held": load("results/heldout.json"),
        "wide": load(wide),
        "matched": load("results/matched.json"),
        "unitSlope": load("results/unit_slope.json"),
        "latency": load("results/latency.json"),
        "release": load("results/release.json"),
        "ablation": load("results/asin_ablation.json"),
        "asin": load("certificates/asin25/spec.json"),
        "asinSpec": load("certificates/asin25/certificate.json")["spec_sha256"],
    }
    ab = store["ablation"]
    frozen = store["release"]["translations"]
    for a, b in (("literal", "baseline"), ("affine+parity+correction", "optimized")):
        if ab[a]["qasm_sha256"] != frozen[b]["qasm_sha256"]:
            raise ValueError("arcsine endpoint mismatch")
    if ab["literal"]["control_sha256"] != ab["affine+parity"]["control_sha256"]:
        raise ValueError("arcsine controls differ")
    if len(store["held"]["rows"]) != 70:
        raise ValueError("incomplete held-out report")
    if len(store["matched"]["rows"]) != 30 or len(store["wide"]["rows"]) != 12:
        raise ValueError("incomplete control or wide report")
    for row in store["held"]["rows"] + store["wide"]["rows"] + store["matched"]["rows"]:
        spec = row.get("spec") or store["held"]["specs"][row["case"]]
        raw = (json.dumps(spec, sort_keys=True, separators=(",", ":")) + "\n").encode()
        if hashlib.sha256(raw).hexdigest() != row["spec_sha256"]:
            raise ValueError("specification drift")
        if (row["status"] == "checked") != ("cost" in row):
            raise ValueError("incorrect status")
    sensitivity = store["unitSlope"]["rows"]
    if len(sensitivity) != 18:
        raise ValueError("incomplete slope sensitivity")
    for key, regime in (("held", "primary"), ("matched", "fixed")):
        for row in store[key]["rows"]:
            if row["method"] != "joint" or row["case"].startswith("stress-"):
                continue
            (control,) = [
                r for r in sensitivity if r["regime"] == regime and r["case"] == row["case"]
            ]
            if (
                control["spec_sha256"] != row["spec_sha256"]
                or control["cost"]["t"] != row["cost"]["t"]
            ):
                raise ValueError("fixed-slope comparison changed")
    keys = {
        "MARK": (UI / "mark.svg").read_text().strip(),
        "CSS": (UI / "style.css").read_text(),
        "SCRIPT": (UI / "app.js").read_text(),
        "FONT": base64.b64encode((UI / "assets/DM-Sans.ttf").read_bytes()).decode(),
        "LICENSE": (UI / "assets/OFL.txt").read_text(),
        "DATA": json.dumps(store, sort_keys=True, separators=(",", ":")).replace("<", r"\u003c"),
    }
    text = (UI / "template.html").read_text()
    for key, val in keys.items():
        text = text.replace("@@" + key + "@@", val)
    return text


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--wide", type=Path, default=ROOT / "results/segmented.json")
    p.add_argument("--out", type=Path, default=UI / "index.html")
    args = p.parse_args()
    contents = render(args.wide)
    if args.check:
        if args.out.read_bytes() != contents.encode("utf-8"):
            raise SystemExit("viewer or measurements changed")
    else:
        args.out.write_bytes(contents.encode("utf-8"))
