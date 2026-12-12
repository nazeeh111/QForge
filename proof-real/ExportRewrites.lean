import ParityData

/-! Print the actual differing sections in forward execution order. -/
open Parity

def instruction : Gate → String
  | .x i => s!"x q[{i.val}];"
  | .cx i j => s!"cx q[{i.val}], q[{j.val}];"
  | .z i => s!"z q[{i.val}];"
  | .cz i j => s!"cz q[{i.val}], q[{j.val}];"
  | .t i => s!"t q[{i.val}];"
  | .tdg i => s!"tdg q[{i.val}];"

def printBody (conditional : Bool) (rev : List Gate) : IO Unit := do
  for g in rev.reverse do
    let x := instruction g
    if conditional then IO.println ("if (m == 1) { " ++ x ++ " }")
    else IO.println x

def main : IO Unit := do
  for i in changes do
    if !accept i then throw (IO.userError "rejected rewrite")
    IO.println "// literal"
    printBody i.controlled i.left
    IO.println "// optimized"
    printBody i.controlled i.right
