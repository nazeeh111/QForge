"""Build the closed Q2.4 numerical theorems directly from the certified tables."""

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qforge import check

PREAMBLE = """import Enclosures

namespace Enclosures
open Real

def decode (v : Nat) : Int := if v < 32 then Int.ofNat v else Int.ofNat v - 64

def Grid (fn : ℝ → ℝ) (table : List Nat) : Prop :=
  ∀ u : ℤ, -16 ≤ u → u ≤ 16 →
    |((decode (table.getD (u % 64).toNat 0) : ℝ) / 16) - fn ((u:ℝ)/16)| ≤ 3/64

theorem negate (fn : ℝ → ℝ) (odd : ∀ r, fn (-r) = -fn r) (a b : ℤ)
    (h : |((b : ℝ)/16) - fn ((a:ℝ)/16)| ≤ 3/64) :
    |(((-b : ℤ) : ℝ)/16) - fn (((-a : ℤ) : ℝ)/16)| ≤ 3/64 := by
  rw [Int.cast_neg, Int.cast_neg, neg_div, neg_div, odd, neg_sub_neg, abs_sub_comm]
  exact h
"""


def render(name):
    s = check.load(ROOT / "examples" / (name + ".json"))
    d = ROOT / "certificates" / name
    check.check(d, s)
    cert = check.load(d / "certificate.json")
    k = s["bits"]
    if not (
        k == 6 and s["domain"] == ["-1", "1"] and s["tolerance"] == "3/64" and s["function"] == name
    ):
        raise ValueError("unexpected signed grid")
    fn = {"atan": "arctan", "asin": "arcsin"}[name]
    table = cert["table"]
    rows = [(u, check.signed(table[u % 64], 6)) for u in range(-16, 17)]
    prefix = name + "Table"
    out = [f"-- {cert['circuit_sha256']}", f"def {prefix} : List Nat := {table}", ""]
    for a, b in sorted(set((abs(x), abs(y)) for x, y in rows)):
        out.append(
            f"private theorem {name}_{a}_{b} : "
            f"|((({b} : ℤ):ℝ)/16) - {fn} ((({a} : ℤ):ℝ)/16)| ≤ 3/64 := by"
        )
        if a == 0:
            out.append(f"  norm_num [Real.{fn}_zero]")
        elif name == "asin" and a == 16:
            out.extend(
                [
                    "  norm_num [Real.arcsin_one]",
                    "  exact abs_le.mpr ⟨by linarith [pi_lt_d2], by linarith [pi_gt_d2]⟩",
                ]
            )
        else:
            out.append(f"  apply {name}Box <;> norm_num [sl, su, cl, cu, lo, hi]")
        out.append("")
    out.extend(
        [f"theorem {name}_grid : Grid {fn} {prefix} := by", "  intro u ha hb", "  interval_cases u"]
    )
    for x, y in rows:
        h = f"{name}_{abs(x)}_{abs(y)}"
        if x < 0:
            h = f"negate {fn} Real.{fn}_neg {abs(x)} {abs(y)} {h}"
        out.append("  · exact " + h)
    out.extend(["", f"#print axioms {name}_grid", ""])
    return "\n".join(out)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    data = PREAMBLE + "\n" + render("atan") + "\n" + render("asin") + "\nend Enclosures\n"
    path = ROOT / "proof-real/Examples.lean"
    if args.check:
        if path.read_text() != data:
            raise SystemExit("real theorem table drift")
    else:
        path.write_text(data)


if __name__ == "__main__":
    main()
