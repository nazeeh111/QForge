import WireLayout

/-! The serializer is used for checking file identity, never as a premise
in the proofs of the circuit or its approximation error. -/
open QForge

def instruction : Gate → String
  | .x t => s!"x {t}"
  | .cx c t => s!"cx {c} {t}"
  | .ccx a b t => s!"ccx {a} {b} {t}"
  | .make a b t => s!"and {a} {b} {t}"
  | .erase a b t => s!"unand {a} {b} {t}"
  | .r0 a b t => s!"r0 {a} {b} {t}"
  | .r1 a b t => s!"r1 {a} {b} {t}"

def main : IO Unit := do
  for g in WideAtan.circuit do
    IO.println (instruction g)
