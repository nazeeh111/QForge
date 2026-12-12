import Normalize

/-! Read one normalized command per line, then print it and every gate
of the list used by the normalization theorem. -/
open Normalize

def gateText : Term → String
  | .x i => s!"x q[{i.val}];"
  | .z i => s!"z q[{i.val}];"
  | .h i => s!"h q[{i.val}];"
  | .s i => s!"s q[{i.val}];"
  | .sdg i => s!"sdg q[{i.val}];"
  | .t i => s!"t q[{i.val}];"
  | .tdg i => s!"tdg q[{i.val}];"
  | .cx i j _ => s!"cx q[{i.val}], q[{j.val}];"
  | .cz i j _ => s!"cz q[{i.val}], q[{j.val}];"

def commandText : Command → String
  | .measure i => s!"m[0] = measure q[{i.val}];"
  | .gate false t => gateText t
  | .gate true t => "if (m == 1) { " ++ gateText t ++ " }"

def wire (s : String) : Option Parity.Wire := do
  let n ← s.toNat?
  if h : n < 100 then some ⟨n,h⟩ else none

def parseCommand (s : String) : Option Command := do
  let [flag,tag,u,v] := s.splitOn " " | none
  guard (flag == "1" || flag == "0")
  let ctrl := flag == "1"
  let i ← wire u
  let j ← wire v
  if h : i = j then
    match tag with
    | "measure" => if ctrl then none else some (.measure i)
    | "x" => some (.gate ctrl (.x i))
    | "z" => some (.gate ctrl (.z i))
    | "h" => some (.gate ctrl (.h i))
    | "s" => some (.gate ctrl (.s i))
    | "sdg" => some (.gate ctrl (.sdg i))
    | "t" => some (.gate ctrl (.t i))
    | "tdg" => some (.gate ctrl (.tdg i))
    | _ => none
  else
    match tag with
    | "cx" => some (.gate ctrl (.cx i j h))
    | "cz" => some (.gate ctrl (.cz i j h))
    | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some cmd := parseCommand line.trimAscii.toString |
      throw (IO.userError "invalid normalized command")
    IO.println ("@" ++ commandText cmd)
    for g in expand cmd do IO.println (commandText g)
