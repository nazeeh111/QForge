import WireCoherent
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic

/-!
The oracle is an isometry on any finite allowed support. Every measurement
record has the same probability for a normalized state, including an
arbitrary reference system. Summing all record-wise outer products gives
the ideal density matrix entry by entry (partial trace over the record).
-/
namespace WideAtan
open QForge AtanChord CheckedAtan
open scoped ComplexConjugate
set_option maxHeartbeats 2000000

def answer (p : Input) := (p.2 + enc (signedCode coefficients p.1)) % 33554432

theorem bits_unique {x y : ℕ} (hx : x < 33554432) (hy : y < 33554432)
    (h : ∀ i < 25, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 25
  · exact h i hi
  · have hpow : 33554432 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 25 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hpow)]

/-- Equality of all output wires identifies both source words. -/
theorem injective {p q : Input} (hp : allowed p) (hq : allowed q) :
    hit (ideal q) (ideal p) = true ↔ q=p := by
  simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro h
    have hx : enc q.1 = enc p.1 := by
      apply bits_unique (by unfold enc; omega) (by unfold enc; omega)
      intro i hi
      simpa [ideal,word,show ¬25+i<25 by omega,show 25+i<2*25 by omega] using h (25+i) (by omega)
    have hb : answer q = answer p := by
      apply bits_unique (by unfold answer; omega) (by unfold answer; omega)
      intro i hi
      simpa [ideal,word,hi,answer] using h i (by omega)
    unfold enc at hx
    unfold allowed at hp hq
    have he : q.1=p.1 := by omega
    unfold answer at hb
    rw [he] at hb
    exact Prod.ext he (by omega)
  · rintro rfl j _
    rfl

variable {R : Type}

theorem at_image (ψ : Input → R → ℂ) (xs : List Input) (hn : xs.Nodup)
    (h : ∀ p ∈ xs, allowed p) (p : Input) (hp : allowed p) (z : R) :
    amplitudeAt ψ (ideal p) z ideal (fun _ => 1) xs = if p ∈ xs then ψ p z else 0 := by
  unfold amplitudeAt
  induction xs with
  | nil => simp
  | cons q xs ih =>
    obtain ⟨hq,hd⟩ := List.nodup_cons.mp hn
    have ha := h q (by simp)
    have he := ih hd (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [List.map_cons,List.sum_cons,he]
    by_cases e : q=p
    · rw [if_pos ((injective hp ha).mpr e)]
      subst q
      simp [hq]
    · rw [if_neg (mt (injective hp ha).mp e)]
      simp [Ne.symm e]

noncomputable def observed (ψ : Input → R → ℂ) (xs : List Input) (dst : Branch.Bits) (z : R) :=
  amplitudeAt ψ dst z (fun p => (finalState p).wire) coefficient xs

noncomputable def reference (ψ : Input → R → ℂ) (xs : List Input) (dst : Branch.Bits) (z : R) :=
  amplitudeAt ψ dst z ideal (fun _ => 1) xs

theorem outside (ψ : Input → R → ℂ) (xs : List Input) (dst : Branch.Bits) (z : R)
    (h : ∀ p ∈ xs, hit (ideal p) dst = false) :
    reference ψ xs dst z = 0 := by
  unfold reference amplitudeAt
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.map_cons,List.sum_cons,h p (by simp),ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    simp

noncomputable def mass (ψ : Input → R → ℂ) (xs : List Input) (zs : List R) : ℝ :=
  (xs.map fun p => (zs.map fun z => ‖ψ p z‖^2).sum).sum

theorem scalar_sum {A : Type} (xs : List A) (g : A → ℝ) (r : ℝ) :
    (xs.map fun x => r*g x).sum = r*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

/-- The support is arbitrary. Distinct input columns have disjoint images,
and every destination outside that image has zero amplitude. -/
theorem normalized (ψ : Input → R → ℂ) (xs : List Input) (zs : List R)
    (hn : xs.Nodup) (h : ∀ p ∈ xs, allowed p) (hψ : mass ψ xs zs = 1)
    (r : Branch.Bits) :
    (∀ dst, (∀ p ∈ xs, hit (ideal p) dst = false) → ∀ z, observed ψ xs dst z = 0) ∧
    mass (fun p => observed ψ xs (ideal p)) xs zs = (1/2:ℝ)^measurements := by
  constructor
  · intro dst hd z
    unfold observed
    rw [(coherent ψ xs h r dst z).2,show amplitudeAt ψ dst z ideal (fun _ => 1) xs = 0
      from outside ψ xs dst z hd,mul_zero]
  · have eq (p : Input) (hp : p ∈ xs) (z : R) : observed ψ xs (ideal p) z = factor * ψ p z := by
      unfold observed
      rw [(coherent ψ xs h r (ideal p) z).2,at_image ψ xs hn h p (h p hp) z,if_pos hp]
    calc
      _ = ‖factor‖^2 * mass ψ xs zs := by
        unfold mass
        rw [← scalar_sum]
        apply congrArg List.sum
        apply List.map_congr_left
        intro p hp
        simp only [eq p hp,norm_mul,mul_pow,scalar_sum]
      _ = _ := by rw [record_probability, hψ, mul_one]

theorem collapse (n : ℕ) (a s t : ℂ) (h : ‖a‖^2 = (1/2:ℝ)^n) :
    (∑ _ : Fin n → Bool, (a*s) * conj (a*t)) = s*conj t := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      nsmul_eq_mul,map_mul,mul_mul_mul_comm a s,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  push_cast
  rw [← mul_assoc,← mul_pow]
  norm_num

/-- Trace out a classical register with one bit per measured erase. -/
theorem trace_out (ψ : Input → R → ℂ) (xs : List Input) (h : ∀ p ∈ xs, allowed p)
    (d e : Branch.Bits) (y z : R) :
    (∑ _ : Fin measurements → Bool, observed ψ xs d y * conj (observed ψ xs e z)) =
      reference ψ xs d y * conj (reference ψ xs e z) := by
  unfold observed
  rw [(coherent ψ xs h (fun _ => false) d y).2,(coherent ψ xs h (fun _ => false) e z).2]
  exact collapse _ factor _ _ record_probability

#print axioms injective
#print axioms normalized
#print axioms trace_out
end WideAtan
