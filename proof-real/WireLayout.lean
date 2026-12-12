import WireRegisters
import AtanArithmetic

/-! The coefficient lookup and full forward circuit. -/
namespace WideAtan
open QForge Wires CheckedAtan

def valueAt (j : ℤ) : ℤ :=
  if j ≤ 1024 then
    let r := coefficients.getD j.toNat (0,0)
    (intercept j.toNat r % 68719476736) / 2048 + 33554432 * slope j.toNat r
  else 0

def table := visit addr.reverse (high ++ slopeReg) (List.range' 50 10) none valueAt

def positive : Code := table ++ multiply ++ accumulate ++ back multiply ++ table ++ addMagnitude

def circuit : Code := mirror ++ positive ++ back mirror

end WideAtan
