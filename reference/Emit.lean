-- Appended after importing the pinned solution or its data-only slice.
-- Lines are JSON arrays. No pretty-printer truncation or generated Lean is trusted for comparison.
private def arr (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"
private def nums (xs : List Nat) := arr (xs.map toString)
private def steps (xs : List (Bool × List Nat)) :=
  arr (xs.map fun (b, ws) => arr [toString b, nums ws])

def encodeOp : Op102 → String
  | .x q => arr ["\"x\"", toString q]
  | .cx c t => arr ["\"cx\"", toString c, toString t]
  | .and4t a b t => arr ["\"and\"", toString a, toString b, toString t]
  | .rccx0 a b t => arr ["\"r0\"", toString a, toString b, toString t]
  | .rccx1 a b t => arr ["\"r1\"", toString a, toString b, toString t]
  | .unand a b t => arr ["\"unand\"", toString a, toString b, toString t]
  | .unquad qs ls t =>
    arr ["\"unquad\"", arr (qs.map fun (a,b) => nums [a,b]), nums ls, toString t]
  | .z q => arr ["\"z\"", toString q]
  | .cz a b => arr ["\"cz\"", toString a, toString b]
  | .hGadget t p n c l =>
    arr ["\"hg\"", toString t, steps p, steps n, toString c, nums l]

def main : IO Unit := do
  for op in fullK25Ops do IO.println (encodeOp op)
