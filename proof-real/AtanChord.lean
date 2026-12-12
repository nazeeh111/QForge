import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A second argument for the segmented arctangent error. The endpoint method
uses short successive differences, independently of the Machin reduction in
the executable verifier. The proofs here hold over the real numbers.
-/
noncomputable section
namespace AtanChord
open Real Set
set_option maxHeartbeats 1200000

private theorem increasing {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x h => hp x (interior_subset h))
  exact hm (mem_Ici.mpr le_rfl) hx hx

theorem short (u : ℝ) (hu : 0 ≤ u) :
    u-u^3/3 ≤ arctan u ∧ arctan u ≤ u-u^3/3+u^5/5 := by
  have hc (x : ℝ) : HasDerivAt (fun t : ℝ => t-t^3/3) (1-x^2) x := by
    convert! (hasDerivAt_id' x).fun_sub (((hasDerivAt_id' x).fun_pow 3).div_const 3) using 1
    norm_num
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^5/5) (x^4) x := by
    convert! ((hasDerivAt_id' x).fun_pow 5).div_const 5 using 1
    norm_num
  have hl := increasing (fun x => (hasDerivAt_arctan x).fun_sub (hc x))
    (by
      intro x _
      have h : 0 < 1+x^2 := by positivity
      rw [sub_nonneg, le_div_iff₀ h]
      nlinarith [sq_nonneg (x^2)]) u hu
  have hr := increasing (fun x => ((hc x).fun_add (hd x)).fun_sub (hasDerivAt_arctan x))
    (by
      intro x _
      have h : 0 < 1+x^2 := by positivity
      rw [sub_nonneg, div_le_iff₀ h]
      nlinarith [sq_nonneg (x^3)]) u hu
  simp only [arctan_zero] at hl hr
  constructor <;> linarith

def delta (j : ℝ) := 1024 / (1048576 + j*(j+1))

theorem step (j : ℝ) (hj : 0 ≤ j) :
    arctan ((j+1)/1024) = arctan (j/1024) + arctan (delta j) := by
  have hp : 0 < 1048576 + j*(j+1) := by positivity
  have hm : j/1024 * delta j < 1 := by
    unfold delta
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    nlinarith [sq_nonneg j]
  rw [arctan_add hm]
  congr 1
  apply (eq_div_iff (by linarith : 1 - j/1024 * delta j ≠ 0)).mpr
  unfold delta
  field_simp
  ring

private theorem diff (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1/(1+y^2)) (-2*x/(1+x^2)^2) x := by
  convert! (hasDerivAt_const x (1 : ℝ)).fun_div
    ((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).fun_pow 2))
    (by dsimp; positivity) using 1
  norm_num

theorem concave : ConcaveOn ℝ (Ici 0) arctan := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0) continuous_arctan.continuousOn
    (fun x _ => (hasDerivAt_arctan x).hasDerivWithinAt)
    (fun x _ => (diff x).hasDerivWithinAt)
  intro x h
  have hx : 0 ≤ x := interior_subset h
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem convex : ConvexOn ℝ (Ici 0) (fun x : ℝ => arctan x + x^2/3) := by
  have dp (x : ℝ) : HasDerivAt (fun t : ℝ => t^2/3) (2*x/3) x := by
    convert! ((hasDerivAt_id' x).fun_pow 2).div_const 3 using 1
    norm_num
  have dq (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t/3) (2/3) x := by
    simpa using ((hasDerivAt_id' x).const_mul (2:ℝ)).div_const 3
  have h (x : ℝ) := (hasDerivAt_arctan x).fun_add (dp x)
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).hasDerivWithinAt)
    (fun x _ => ((diff x).fun_add (dq x)).hasDerivWithinAt)
  intro x _
  have hp : 0 < (1+x^2)^2 := by positivity
  have hle : -(2/3 : ℝ) ≤ -2*x/(1+x^2)^2 := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg (x^2-1/3), sq_nonneg (x-9/16)]
  linarith

/-- One chord of length 1/1024, with a one-sided interpolation error. -/
theorem chord (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let b := a + 1/1024
    let line := (1-t)*arctan a + t*arctan b
    line ≤ arctan (a+t/1024) ∧ arctan (a+t/1024) ≤ line + 1/12582912 := by
  have hb : a + 1/1024 ∈ Ici (0:ℝ) := mem_Ici.mpr (by linarith)
  have lo := concave.2 (mem_Ici.mpr ha) hb (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  have hi := convex.2 (mem_Ici.mpr ha) hb (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul, show (1-t)*a+t*(a+1/1024) = a+t/1024 by ring] at lo hi
  exact ⟨lo, by nlinarith [sq_nonneg (t-1/2)]⟩

end AtanChord
