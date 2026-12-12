import AtanEndpoints

/-!
A kernel-reducible certificate for signed Q2.23 increments. A normal
bin has 8192 inputs and the terminal bin has only its left endpoint.
The intercept contains a half-unit rounding offset.
-/
namespace AtanChord
open Real
set_option maxHeartbeats 1400000

abbrev Row := ℕ × ℕ

def fits (j a c gap : ℕ) : Bool :=
  decide (a + 2*j + gap ≤ c*1048576 ∧ c*1048576 ≤ a+8796093)

def accept : List Row → ℕ → ℕ → Bool
  | [], _, _ => false
  | (c,b)::rs, j, a =>
    if j = 1024 then rs.isEmpty && fits j a c 0
    else
      let z := a+increment j
      fits j a c 5184921 && fits (j+1) z (c+4*b) 5184921 && accept rs (j+1) z

def rounded (r : Row) (u : ℕ) : ℕ := (2048*r.1 + u*r.2) / 16384

def magnitude (rs : List Row) (x : ℕ) : ℕ :=
  rounded (rs.getD (x/8192) (0,0)) (x%8192)

def signedCode (rs : List Row) (x : ℤ) : ℤ :=
  let z := (magnitude rs x.natAbs : ℤ)
  if x < 0 then -z else z

noncomputable def line (r : Row) (u : ℕ) : ℝ :=
  ((r.1 : ℝ) + (u:ℝ)*r.2/2048)/67108864 - 1/16777216

noncomputable def radius : ℝ := 1/8000000 - 1/16777216

theorem quantize (r : Row) (u : ℕ) :
    |(rounded r u : ℝ) / 8388608 - line r u| ≤ 1/16777216 := by
  have h := quotient (2048*r.1 + u*r.2) 16384 (by decide)
  change (rounded r u : ℝ) * ((16384 : ℕ):ℝ) ≤ _ ∧
         _ < ((rounded r u : ℝ)+1) * ((16384 : ℕ):ℝ) at h
  push_cast at h
  unfold line
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem endpoint {j a c : ℕ} (he : Encloses j a) (h : fits j a c 5184921 = true) :
    1/12582912 - radius ≤ (c:ℝ)/67108864-1/16777216 - arctan ((j:ℝ)/1024) ∧
    (c:ℝ)/67108864-1/16777216 - arctan ((j:ℝ)/1024) ≤ radius := by
  simp only [fits, decide_eq_true_eq] at h
  have l : (a:ℝ) + 2*j + 5184921 ≤ (c:ℝ)*1048576 := by exact_mod_cast h.1
  have r : (c:ℝ)*1048576 ≤ (a:ℝ)+8796093 := by exact_mod_cast h.2
  unfold Encloses at he
  unfold radius
  constructor <;> linarith

theorem interior_bound {j a c b : ℕ} (he : Encloses j a)
    (h₀ : fits j a c 5184921 = true)
    (h₁ : fits (j+1) (a+increment j) (c+4*b) 5184921 = true)
    {u : ℕ} (hu : u < 8192) :
    |line (c,b) u - arctan (((j:ℝ)*8192+u)/8388608)| ≤ radius := by
  have e₀ := endpoint he h₀
  have e₁ := endpoint (advance j a he) h₁
  push_cast at e₁
  rw [show ((j:ℝ)+1)/1024 = (j:ℝ)/1024 + 1/1024 by ring] at e₁
  let t := (u:ℝ)/8192
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    have : (u:ℝ) < 8192 := by exact_mod_cast hu
    unfold t
    linarith
  have hn := sub_nonneg.mpr ht'
  have ch := chord ((j:ℝ)/1024) t (by positivity) ht ht'
  rw [show ((j:ℝ)*8192+u)/8388608 = (j:ℝ)/1024 + t/1024 by unfold t; ring]
  have hl := add_le_add (mul_le_mul_of_nonneg_left e₀.1 hn) (mul_le_mul_of_nonneg_left e₁.1 ht)
  have hr := add_le_add (mul_le_mul_of_nonneg_left e₀.2 hn) (mul_le_mul_of_nonneg_left e₁.2 ht)
  have id : line (c,b) u = (1-t)*((c:ℝ)/67108864 - 1/16777216) +
      t*(((c:ℝ)+4*b)/67108864 - 1/16777216) := by
    unfold line t
    dsimp
    ring
  rw [id]
  exact abs_le.mpr ⟨by linarith only [hl,ch.2], by linarith only [hr,ch.1]⟩

theorem last_bound {j a c b : ℕ} (he : Encloses j a) (h : fits j a c 0 = true) :
    |line (c,b) 0 - arctan (((j:ℝ)*8192+0)/8388608)| ≤ radius := by
  simp only [fits, decide_eq_true_eq, Nat.add_zero] at h
  have l : (a:ℝ) + 2*j ≤ (c:ℝ)*1048576 := by exact_mod_cast h.1
  have r : (c:ℝ)*1048576 ≤ (a:ℝ)+8796093 := by exact_mod_cast h.2
  unfold Encloses at he
  rw [show ((j:ℝ)*8192+0)/8388608 = (j:ℝ)/1024 by ring]
  simp only [line, radius, Nat.cast_zero, zero_mul, zero_div, add_zero]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem row_bound (rs : List Row) (j a i u : ℕ)
    (he : Encloses j a) (h : accept rs j a = true)
    (hi : j+i ≤ 1024) (hu : u < 8192) (hs : j+i = 1024 → u = 0) :
    |line (rs.getD i (0,0)) u - arctan ((((j+i:ℕ):ℝ)*8192+u)/8388608)| ≤ radius := by
  induction rs generalizing j a i with
  | nil => simp [accept] at h
  | cons r rs ih =>
    obtain ⟨c,b⟩ := r
    rw [accept] at h
    by_cases hj : j=1024
    · have hz : i=0 := by omega
      have hu' := hs (by omega)
      simp only [if_pos hj, Bool.and_eq_true] at h
      rw [hz, Nat.add_zero, hu', Nat.cast_zero, List.getD_cons_zero]
      exact last_bound he h.2
    · simp only [if_neg hj, Bool.and_eq_true] at h
      cases i with
      | zero =>
        rw [Nat.add_zero, List.getD_cons_zero]
        exact interior_bound he h.1.1 h.1.2 hu
      | succ i =>
        rw [List.getD_cons_succ, show j+i.succ = (j+1)+i by omega]
        exact ih (j+1) (a+increment j) i (advance j a he) h.2 (by omega) (by omega)

theorem magnitude_bound {rs : List Row} (h : accept rs 0 0 = true)
    (x : ℕ) (hx : x ≤ 8388608) :
    |(magnitude rs x:ℝ)/8388608 - arctan ((x:ℝ)/8388608)| ≤ 1/8000000 := by
  have hh := row_bound rs 0 0 (x/8192) (x%8192) start h (by omega) (by omega) (by omega)
  rw [Nat.zero_add] at hh
  have id : ((x/8192:ℕ):ℝ)*8192+((x%8192:ℕ):ℝ) = (x:ℝ) := by
    exact_mod_cast Nat.div_add_mod' x 8192
  rw [id] at hh
  have hq := abs_le.mp (quantize (rs.getD (x/8192) (0,0)) (x%8192))
  unfold magnitude
  unfold radius at hh
  have hl := abs_le.mp hh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem signed_bound {rs : List Row} (h : accept rs 0 0 = true)
    (x : ℤ) (hx : -8388608 ≤ x ∧ x ≤ 8388608) :
    |(signedCode rs x:ℝ)/8388608 - arctan ((x:ℝ)/8388608)| ≤ 1/8000000 := by
  have hm := magnitude_bound h x.natAbs (by omega)
  unfold signedCode
  by_cases hn : x < 0
  · have id : (x:ℝ) = -((x.natAbs:ℕ):ℝ) := by exact_mod_cast (show x = -(x.natAbs:ℤ) by omega)
    simp only [if_pos hn, Int.cast_neg, Int.cast_natCast, id, neg_div, arctan_neg]
    rw [neg_sub_neg, abs_sub_comm]
    exact hm
  · have id : (x:ℝ) = ((x.natAbs:ℕ):ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun a : ℤ => (a:ℝ)) (show x = (x.natAbs:ℤ) by omega)
    simpa only [if_neg hn, Int.cast_natCast, id] using hm

end AtanChord
