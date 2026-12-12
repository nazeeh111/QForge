import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

namespace Resolution

/-- The endpoint of the five-bit stress case fails for every integer
increment. This obstruction holds even without a workspace constraint. -/
theorem asin_endpoint (z : ℤ) :
    (3:ℝ)/56 < |(z:ℝ)/8 - Real.arcsin 1| := by
  rw [Real.arcsin_one]
  by_cases h : z ≤ 12
  · have hz : (z:ℝ) ≤ 12 := by exact_mod_cast h
    have hπ := Real.pi_gt_d2
    have := neg_le_abs ((z:ℝ)/8 - Real.pi/2)
    linarith
  · have hz : (13:ℝ) ≤ z := by exact_mod_cast (show 13 ≤ z by omega)
    have hπ := Real.pi_lt_d4
    have := le_abs_self ((z:ℝ)/8 - Real.pi/2)
    linarith

theorem no_five_bit_asin (z : ℤ) :
    ¬ |(z:ℝ)/8 - Real.arcsin 1| ≤ 1/1000 := by
  linarith [asin_endpoint z]

#print axioms no_five_bit_asin
end Resolution
