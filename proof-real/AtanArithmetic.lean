import Recoding
import CheckedAtan

/-!
Word-level semantics for the folded Q2.23 multiplier. The high padding
is the accumulator's lower 24 bits. Its remaining bit pads the product
from below. Both are read again after accumulation, so the return path
must permit different values. The gate-level stage checks are external.
-/
namespace CheckedAtan
open Recoding AtanChord
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def top (b : ℤ) := b / 16777216
def pad (b : ℤ) := b % 16777216
def join (b y : ℤ) := pad b + 16777216 * (y % 2)

def product (a B b : ℤ) (u : ℕ) :=
  (2*a + top b - adjusted B 8192 (pad b) 13 u) % 137438953472

def unproduct (y B b : ℤ) (u : ℕ) :=
  (2*(y/2) + top b + adjusted B 8192 (pad b) 13 u) % 137438953472

/-- Return the accumulator and the product register just before unlookup.
All address, slope and scratch preservation is checked at each stage. -/
def wordRun (a B b : ℤ) (u v : ℕ) : ℤ × ℤ :=
  let y := product a B b u
  let c := (join b y + extend (y/2)) % 33554432
  let y' := unproduct y B c u
  ((join c y' + v) % 33554432, y'/2)

private theorem top_bit {b : ℤ} (hb : 0 ≤ b ∧ b < 33554432) : 0 ≤ top b ∧ top b ≤ 1 := by
  unfold top
  omega

private theorem split {b : ℤ} (hb : 0 ≤ b ∧ b < 33554432) (p : ℤ) :
    join b (2*p + top b) = b ∧ (2*p + top b)/2 = p := by
  unfold join pad top
  omega

theorem word_correct (a B b : ℤ) (u v : ℕ) (hu : u < 8192) (hb : 0 ≤ b ∧ b < 33554432) :
    wordRun a B b u v = ((b + extend (a-u*B) + v) % 33554432, a % 68719476736) := by
  let z := a-u*B
  let c := (b + extend z) % 33554432
  have hc : 0 ≤ c ∧ c < 33554432 := by unfold c; omega
  have h := restore B 8192 (pad b) (pad c) a (top b) (top c) (top_bit hb) (top_bit hc) u hu
  have fwd : product a B b u = 2*(z % 68719476736) + top b := h.1
  have rev : unproduct (product a B b u) B c u = 2*(a % 68719476736) + top c := by
    unfold unproduct
    rw [fwd, (split hb _).2]
    exact h.2
  have mid : (join b (product a B b u) + extend (product a B b u/2)) % 33554432 = c := by
    rw [fwd, (split hb _).1, (split hb _).2]
    simp only [c, extend, Int.emod_emod]
  dsimp only [wordRun]
  rw [mid, rev, (split hc _).1, (split hc _).2]
  congr 1
  unfold c z
  omega

def rowOK (j : ℕ) (r : Row) : Bool :=
  decide (r.1 < 134217728 ∧ r.2 ≤ 16384 ∧ (j=1024 ∨ 8192 < r.2) ∧
    2048*r.1 < 34359738368 + 134217728*j ∧
    8191*(16384-r.2)+134217728*j ≤ 34359738368+2048*r.1)

def layout : List Row → ℕ → Bool
  | [], j => j == 1025
  | r::rs, j => rowOK j r && layout rs (j+1)

theorem layout_ok : layout coefficients 0 = true := by
  set_option maxHeartbeats 0 in decide +kernel

theorem lookup_ok {rs : List Row} {j : ℕ} (h : layout rs j = true)
    (i : ℕ) (hi : j+i ≤ 1024) : rowOK (j+i) (rs.getD i (0,0)) = true := by
  induction rs generalizing j i with
  | nil =>
    simp [layout] at h
    omega
  | cons r rs ih =>
    simp only [layout, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getD_cons_succ, show j+i.succ = (j+1)+i by omega]
      exact ih h.2 i (by omega)

def intercept (j : ℕ) (r : Row) : ℤ := 2048*((r.1:ℤ)-8*((j:ℤ)*8192))
def slope (j : ℕ) (r : Row) : ℤ := if j=1024 then 0 else 16384-(r.2:ℤ)

theorem load_bounds {r : Row} {j u : ℕ}
    (h : rowOK j r = true) (hu : u < 8192) (hs : j=1024 → u=0) :
    0 ≤ slope j r ∧ slope j r < 8192 ∧
    extend (intercept j r-u*slope j r) + (j*8192+u:ℕ) = (rounded r u:ℤ) := by
  simp only [rowOK, decide_eq_true_eq] at h
  have hr : 0 ≤ slope j r ∧ slope j r < 8192 := by
    unfold slope
    split <;> omega
  have hp : (u:ℤ) * slope j r = (u:ℤ)*(16384-r.2) := by
    unfold slope
    split
    · rename_i he
      simp [hs he]
    · rfl
  have hb : (u:ℤ)*(16384-r.2) ≤ 8191*(16384-(r.2:ℤ)) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h0 : 0 ≤ (u:ℤ)*(16384-r.2) := mul_nonneg (by omega) (by omega)
  have hh : -34359738368 ≤ 2048*((r.1:ℤ)-8*((j:ℤ)*8192)) - u*(16384-(r.2:ℤ)) ∧
      2048*((r.1:ℤ)-8*((j:ℤ)*8192)) - u*(16384-(r.2:ℤ)) < 34359738368 := by omega
  refine ⟨hr.1, hr.2, ?_⟩
  rw [hp, intercept, rounded, Int.natCast_ediv]
  push_cast
  exact residual ((j:ℤ)*8192) u r.1 r.2 hh

def selected (v : ℕ) := coefficients.getD (v/8192) (0,0)

def positiveRun (v : ℕ) (b : ℤ) :=
  let j := v/8192
  wordRun (intercept j (selected v)) (slope j (selected v)) b (v%8192) v

theorem positive_correct (v : ℕ) (hv : v ≤ 8388608) (b : ℤ) (hb : 0 ≤ b ∧ b < 33554432) :
    positiveRun v b = ((b + magnitude coefficients v) % 33554432,
      intercept (v/8192) (selected v) % 68719476736) := by
  have h : rowOK (v/8192) (selected v) = true := by
    simpa only [selected, Nat.zero_add] using lookup_ok layout_ok (v/8192) (by omega)
  have eq := (load_bounds (u:=v%8192) h (by omega) (by omega)).2.2
  rw [Nat.div_add_mod'] at eq
  unfold positiveRun magnitude
  rw [word_correct _ _ _ _ _ (by omega) hb, add_assoc, eq]
  rfl

def signedRun (x b : ℤ) : ℤ × ℤ :=
  let out := positiveRun x.natAbs (if x < 0 then 33554431-b else b)
  (if x < 0 then 33554431-out.1 else out.1, out.2)

/-- The exact accumulator and the word that must be present to erase the
lookup. The scalar theorem is separately stated against real arctangent. -/
theorem signed_arithmetic (x b : ℤ) (hx : -8388608 ≤ x ∧ x ≤ 8388608)
    (hb : 0 ≤ b ∧ b < 33554432) :
    signedRun x b = ((b+signedCode coefficients x) % 33554432,
      intercept (x.natAbs/8192) (selected x.natAbs) % 68719476736) := by
  have hv : x.natAbs ≤ 8388608 := by omega
  by_cases hn : x < 0
  · simp only [signedRun, signedCode, if_pos hn,
      positive_correct _ hv (33554431-b) (by omega), reflect]
    rw [sub_eq_add_neg]
  · simp only [signedRun, signedCode, if_neg hn, positive_correct _ hv b hb]

#print axioms signed_arithmetic
end CheckedAtan
