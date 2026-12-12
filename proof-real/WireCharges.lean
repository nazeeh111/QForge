import WireFees

/-! Direct kernel counts of the non-lookup blocks, including both
orientations and the signed accumulator correction. -/
namespace WideAtan
open QForge Wires
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

def count : Code → ℕ → ℕ → ℕ × ℕ
  | [], t, m => (t,m)
  | g::gs, t, m => count gs (t + g.ts) (m + g.measures)

theorem count_eq (gs : Code) (t m : ℕ) : count gs t m = (t,m) + price gs := by
  induction gs generalizing t m with
  | nil => simp [count,price]
  | cons g gs ih =>
    rw [count,ih]
    simp [price,Prod.mk_add_mk,add_assoc]

theorem price_count (p : Code) : price p = count p 0 0 := by
  rw [count_eq]
  change price p = (0:ℕ × ℕ) + price p
  rw [zero_add]

set_option maxHeartbeats 0 in
theorem arithmetic_cost :
    price mirror = (92,23) ∧ price (back mirror) = (92,23) ∧
    price multiply = (3856,0) ∧ price (back multiply) = (3856,0) ∧
    price accumulate = (232,0) ∧ price addMagnitude = (96,24) := by
  simp only [price_count]
  decide +kernel

#print axioms arithmetic_cost
end WideAtan
