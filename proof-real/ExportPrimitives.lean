import SmallPhysical

/-! Exact rendering for byte comparison. The mathematical theorems
use the numbered instruction list, independent of the output text. -/
open QForge Physical LocalGates

def opLine : Op → String
  | .x t => s!"x q[{t}];"
  | .cx a t => s!"cx q[{a}], q[{t}];"
  | .h t => s!"h q[{t}];"
  | .phase t 1 => s!"t q[{t}];"
  | .phase t 2 => s!"s q[{t}];"
  | .phase t 6 => s!"sdg q[{t}];"
  | .phase t 7 => s!"tdg q[{t}];"
  | .phase _ _ => "unsupported phase"

def instrLine : Instr → String
  | .gate g => opLine g
  | .measure t => s!"m[0] = measure q[{t}];"
  | .ifCZ a b => "if (m == 1) { " ++ s!"cz q[{a}], q[{b}];" ++ " }"
  | .ifX t => "if (m == 1) { " ++ s!"x q[{t}];" ++ " }"

def printProgram (n : ℕ) (adaptive : Bool) (gs : List Instr) : IO Unit := do
  IO.println "OPENQASM 3.0;"
  IO.println "include \"stdgates.inc\";"
  IO.println s!"qubit[{n}] q;"
  if adaptive then IO.println "bit[1] m;"
  for g in gs do
    IO.println (instrLine g)

def main : IO Unit := do
  printProgram 100 true WideAtan.program
  printProgram 22 true (primitives QForge.Checked_3bc737b18c25ff2d004c.circuit)
  printProgram 20 false (primitives QForge.Checked_0eb0386dde69b8f74211.circuit)
