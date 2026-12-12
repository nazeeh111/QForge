import QuantumComputationDiscoveries.Primitives.Arcsin

/-! Read the actual DynamicCircuit produced by the pinned solution. No
instruction macro or cost formula is used. The one classical variable is
written by single-qubit measurements, so both predicate values can be read
directly from the exported circuit. -/
open QuantumComputation QuantumComputation.Specs QuantumComputation.Specs.ArcsinImpl
namespace ReadDynamic

def first : QRegister 50 100 :=
  ⟨⟨fun i => ⟨i.val,by omega⟩, by intro i j e; exact Fin.ext (congrArg (fun v : Fin 100 => v.val) e)⟩⟩

def last : QRegister 50 100 :=
  ⟨⟨fun i => ⟨50+i.val,by omega⟩, by
    intro i j e
    have h : 50+i.val = 50+j.val := congrArg Fin.val e
    exact Fin.ext (Nat.add_left_cancel h)⟩⟩

def emit (ctrl : Bool) (line : String) : IO Unit :=
  if ctrl then IO.println ("if (m == 1) { " ++ line ++ " }") else IO.println line

def unit (ctrl : Bool) : Circuit 100 → IO Unit
  | .identity => pure ()
  | .gate .x r => emit ctrl s!"x q[{(r 0).val}];"
  | .gate .z r => emit ctrl s!"z q[{(r 0).val}];"
  | .gate .h r => emit ctrl s!"h q[{(r 0).val}];"
  | .gate .s r => emit ctrl s!"s q[{(r 0).val}];"
  | .gate .t r => emit ctrl s!"t q[{(r 0).val}];"
  | .gate .cnot r => emit ctrl s!"cx q[{(r 0).val}], q[{(r 1).val}];"
  | .gate _ _ => throw (IO.userError "unsupported upstream primitive")
  | .seq a b => do
    unit ctrl a
    unit ctrl b

def dump : DynamicCircuit Unit 100 → IO Unit
  | .circuit c => unit false c
  | .measure _ r => IO.println s!"m[0] = measure q[{(r 0).val}];"
  | .seq a b => do
    dump a
    dump b
  | @DynamicCircuit.qIf _ _ b inst yes no => do
    letI := inst
    if decide (b (fun _ => 0)) || !(decide (b (fun _ => 1))) then
      throw (IO.userError "unexpected upstream guard")
    else
      match yes, no with
      | .circuit c, .circuit .identity => unit true c
      | _, _ => throw (IO.userError "unexpected upstream branch")

end ReadDynamic

def main : IO Unit :=
  ReadDynamic.dump (k25DynCircuit () ReadDynamic.first ReadDynamic.last)
