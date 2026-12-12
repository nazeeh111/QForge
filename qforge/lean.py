"""Deterministically emit a closed kernel certificate for an already checked bundle."""

import argparse
from pathlib import Path

from . import check


def source(spec, directory):
    if spec["bits"] > 10:
        raise check.Rejected("the Lean truth-table emitter accepts small-grid circuits only")
    directory = Path(directory)
    check.check(directory, spec)
    ir = check.load(directory / "circuit.json")
    proof = check.load(directory / "certificate.json")
    n = ir["qubits"]
    k = spec["bits"]
    t = proof["resources"]["t"]
    m = proof["resources"]["measurements"]
    ts = {"ccx": 7, "r0": 4, "r1": 4, "and": 4}
    if sum(ts.get(g[0], 0) for g in ir["ops"]) != t or sum(g[0] == "unand" for g in ir["ops"]) != m:
        raise check.Rejected("expanded resources differ from the Lean macro cost")
    rename = {"and": "make", "unand": "erase"}
    gs = ",\n  ".join("." + rename.get(g, g) + " " + " ".join(map(str, w)) for g, *w in ir["ops"])
    table = ", ".join(map(str, proof["table"]))
    # Only checked integers, gate tags and hex digits are interpolated.
    name = "Checked_" + proof["circuit_sha256"][:20]
    return f"""import QForge.Semantics

-- Recreate with python -m qforge.lean. The independent binder checks the full file.
-- Specification SHA256 {proof["spec_sha256"]}
-- Circuit SHA256 {proof["circuit_sha256"]}
-- OpenQASM SHA256 {proof["qasm_sha256"]}
namespace QForge.{name}
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def circuit : List Gate := [
  {gs}]

def table : List Nat := [{table}]

theorem checked : verify {k} {n} circuit table = true := by decide +kernel

theorem correct : Implements {k} {n} circuit table := sound checked

theorem resources :
    (circuit.map Gate.ts).sum = {t} ∧ (circuit.map Gate.measures).sum = {m} ∧
    {n} ≤ 2*{k} + {spec["workspace"]} := by decide +kernel

theorem superposition {{A : Type}} [Zero A] [Neg A] [Add A]
    (ψ : Pair {k} → A) (inputs : List (Pair {k})) (dst : Nat → Bool) :
    amplitude {n} (fun p => run scalar circuit (basis {k} p.1.val p.2.val)) ψ inputs dst =
    amplitude {n} (fun p => basis {k} p.1.val ((p.2.val + table.getD p.1.val 0) % 2^{k}))
      ψ inputs dst := coherent correct ψ inputs dst

#print axioms correct
#print axioms superposition
#print axioms resources
end QForge.{name}
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec", type=Path)
    p.add_argument("bundle", type=Path)
    p.add_argument("file", type=Path)
    p.add_argument("--check", action="store_true", help="compare bytes instead of creating a proof")
    args = p.parse_args()
    data = source(check.load(args.spec), args.bundle).encode()
    if args.check:
        if args.file.read_bytes() != data:
            raise SystemExit("Lean theorem/IR binding mismatch")
    else:
        with args.file.open("xb") as f:
            f.write(data)


if __name__ == "__main__":
    main()
