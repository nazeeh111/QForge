import WireTable
import WireLayout
import Mathlib.Analysis.Real.Pi.Bounds

/-!
The unrestricted accumulator, coherent oracle and approximation claims
refer to the gate list defined in WireLayout. The only table-specific
hypotheses are discharged by the kernel checks of the released coefficients.
-/
namespace WideAtan
open QForge Wires CheckedAtan AtanChord
set_option maxHeartbeats 2000000

theorem positive_ok (v : ℕ) (b : ℤ) (hv : v ≤ 8388608) :
    Flow positive (clean v b) (clean v (b + magnitude coefficients v)) false := by
  let j := v/8192
  let r := selected v
  let a := intercept j r
  let B := slope j r
  have hj : j ≤ 1024 := by unfold j; omega
  have ho : rowOK j r = true := by
    change rowOK j (coefficients.getD j (0,0)) = true
    simpa only [Nat.zero_add] using lookup_ok layout_ok j (by omega)
  have h := load_bounds (u:=v%8192) ho (by omega) (by unfold j; omega)
  have hb : 0 ≤ B ∧ B < 8192 := ⟨h.1,h.2.1⟩
  have ha : a%2048=0 := by unfold a intercept; omega
  have he : valueAt (v/8192:ℕ) = packedRow a B := by
    change valueAt (j:ℤ) = _
    rw [valueAt, if_pos (by omega)]
    simp only [Int.toNat_natCast]
    rfl
  have eq : Recoding.extend (a-(v%8192:ℕ)*B) + v = (magnitude coefficients v:ℤ) := by
    have e := h.2.2
    unfold j at e
    rw [Nat.div_add_mod'] at e
    exact e
  let delta := Recoding.extend (a-(v%8192:ℕ)*B)
  have l := (both_lookups v b a B valueAt hv he ha).1
  have m := middle_ok v b a B hb
  have k := (both_lookups v (b+delta) a B valueAt hv he ha).2
  have g := addMagnitude_ok v (b+delta) hv
  rw [add_assoc, show delta+v = (magnitude coefficients v:ℤ) from eq] at g
  have result := ((l.seq m).seq k).seq g
  exact result.rename (by simp only [middle,lookup,positive,table,List.append_assoc])

theorem oracle (x b : ℤ) (hx : -8388608 ≤ x ∧ x ≤ 8388608) :
    Flow circuit (initial x b) (initial x (b+signedCode coefficients x)) false := by
  have p := mirror_ok x b hx
  have q := (positive_ok x.natAbs (flipWord (sign x) b) (by omega)).frame (bit 49 (sign x))
  have t := (mirror_ok x (b+signedCode coefficients x) hx).rev
  have eq : flipWord (sign x) (b+signedCode coefficients x) =
      flipWord (sign x) b + magnitude coefficients x.natAbs := by
    by_cases h : x < 0 <;> simp [signedCode,flipWord,sign,h]
    ring
  rw [eq] at t
  exact (p.seq q).seq t

/-- Every accumulator, every physical data and scratch bit, no bad gate
preconditions and no residual sign. The action is modular even at wrap. -/
theorem circuit_correct (x : ℤ) (b : ℕ) (hx : -8388608 ≤ x ∧ x ≤ 8388608)
    (hb : b < 33554432) :
    Valid 100 (run scalar circuit (basis 25 (enc x) b))
      (word 25 (enc x) ((b+enc (signedCode coefficients x)) % 33554432)) := by
  have h := execute (oracle x b hx)
  have i : enc (b:ℤ) = b := by unfold enc; omega
  have j : enc ((b:ℤ)+signedCode coefficients x) =
      (b+enc (signedCode coefficients x))%33554432 := by unfold enc; omega
  rw [i,j] at h
  exact h

def decode (n : ℕ) : ℤ := if n < 16777216 then n else (n:ℤ)-33554432

theorem range_ok (x : ℤ) (hx : -8388608 ≤ x ∧ x ≤ 8388608) :
    -16777216 ≤ signedCode coefficients x ∧ signedCode coefficients x < 16777216 := by
  have h := abs_le.mp (signed_grid x hx)
  have l := Real.neg_pi_div_two_lt_arctan ((x:ℝ)/8388608)
  have u := Real.arctan_lt_pi_div_two ((x:ℝ)/8388608)
  have hp := Real.pi_lt_d4
  have hl : -(16777216:ℝ) ≤ (signedCode coefficients x:ℝ) := by linarith
  have hu : (signedCode coefficients x:ℝ) < 16777216 := by linarith
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem decoded_error (x : ℤ) (hx : -8388608 ≤ x ∧ x ≤ 8388608) :
    |(decode (enc (signedCode coefficients x)):ℝ) / 8388608 -
      Real.arctan ((x:ℝ)/8388608)| ≤ 1/8000000 := by
  have h := range_ok x hx
  have e : decode (enc (signedCode coefficients x)) = signedCode coefficients x := by
    unfold decode enc
    split <;> omega
  rw [e]
  exact signed_grid x hx

#print axioms circuit_correct
#print axioms decoded_error
end WideAtan
