import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
Independent real enclosures for the Q2.4 examples. These use the
triple-angle and double-angle formulae and Mathlib's local sine bound.
The Python checker uses different (higher-order) Taylor intervals.
-/
noncomputable section
namespace Enclosures
open Real

def lo (x : ℝ) := x - x^3/6 - x^5/100
def hi (x : ℝ) := x - x^3/6 + x^5/100

def sl (x : ℝ) := 3*lo (x/3) - 4*(hi (x/3))^3
def su (x : ℝ) := 3*hi (x/3) - 4*(lo (x/3))^3
def cl (x : ℝ) := 1 - 2*(hi (x/2))^2
def cu (x : ℝ) := 1 - 2*(lo (x/2))^2

theorem small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    0 ≤ lo x ∧ lo x ≤ sin x ∧ sin x ≤ hi x := by
  have hh := abs_le.mp (Real.sin_bound (x := x) (by rwa [abs_of_nonneg hx]))
  rw [abs_of_nonneg hx] at hh
  have h3 : x^3 ≤ x := by simpa using pow_le_of_le_one hx h (by decide : 3 ≠ 0)
  have h5 : x^5 ≤ x := by simpa using pow_le_of_le_one hx h (by decide : 5 ≠ 0)
  unfold lo hi
  exact ⟨by linarith, by linarith [hh.1], by linarith [hh.2]⟩

theorem sine {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3/2) :
    sl x ≤ sin x ∧ sin x ≤ su x := by
  have ⟨h0,h1,h2⟩ := small (x := x/3) (by linarith) (by linarith)
  have h3 := pow_le_pow_left₀ h0 h1 3
  have h4 := pow_le_pow_left₀ (h0.trans h1) h2 3
  have he := sin_three_mul (x/3)
  rw [show (3 : ℝ)*(x/3) = x by ring] at he
  unfold sl su
  constructor <;> linarith

theorem cosine {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3/2) :
    cl x ≤ cos x ∧ cos x ≤ cu x := by
  have ⟨h0,h1,h2⟩ := small (x := x/2) (by linarith) (by linarith)
  have h3 := pow_le_pow_left₀ h0 h1 2
  have h4 := pow_le_pow_left₀ (h0.trans h1) h2 2
  have he := cos_two_mul_eq_one_sub (x/2)
  rw [show (2 : ℝ)*(x/2) = x by ring] at he
  unfold cl cu
  constructor <;> linarith

lemma inrange {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 3/2) :
    u ∈ Set.Ioo (-(π/2)) (π/2) := by
  constructor <;> linarith [Real.pi_gt_d2]

theorem asinBox (x z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (a : 0 ≤ z - 3/64) (b : z + 3/64 ≤ 3/2)
    (l : su (z-3/64) ≤ x) (r : x ≤ sl (z+3/64)) : |z - arcsin x| ≤ 3/64 := by
  have ha : z-3/64 ≤ 3/2 := by linarith
  have hb : 0 ≤ z+3/64 := by linarith
  have hy : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx'⟩
  have h1 := (Real.le_arcsin_iff_sin_le (Set.Ioo_subset_Icc_self (inrange a ha)) hy).mpr
    ((sine a ha).2.trans l)
  have h2 := (Real.arcsin_le_iff_le_sin hy (Set.Ioo_subset_Icc_self (inrange hb b))).mpr
    (r.trans (sine hb b).1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem atanBox (x z : ℝ) (hx : 0 ≤ x)
    (a : 0 ≤ z - 3/64) (b : z + 3/64 ≤ 3/2)
    (l : su (z-3/64) ≤ x * cl (z-3/64)) (r : x * cu (z+3/64) ≤ sl (z+3/64)) :
    |z - arctan x| ≤ 3/64 := by
  have ha : z-3/64 ≤ 3/2 := by linarith
  have hb : 0 ≤ z+3/64 := by linarith
  have lc := inrange a ha
  have rc := inrange hb b
  have h1 : tan (z-3/64) ≤ x := by
    rw [tan_eq_sin_div_cos, div_le_iff₀ (cos_pos_of_mem_Ioo lc)]
    exact (sine a ha).2.trans (l.trans (mul_le_mul_of_nonneg_left (cosine a ha).1 hx))
  have h2 : x ≤ tan (z+3/64) := by
    rw [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo rc)]
    exact (mul_le_mul_of_nonneg_left (cosine hb b).2 hx).trans (r.trans (sine hb b).1)
  have h3 := arctan_mono h1
  have h4 := arctan_mono h2
  rw [arctan_tan lc.1 lc.2] at h3
  rw [arctan_tan rc.1 rc.2] at h4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Enclosures
