import PrimitiveOracle
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Normalization on the actual primitive program. Sum over *all* wire
assignments and each component of a finite reference system. The images
have finite support and are not counted with multiplicity. -/
namespace WideAtan
open Branch Physical QForge
set_option maxHeartbeats 2500000

variable {R : Type} [Fintype R]

noncomputable def totalMass (φ : R → Wave) : ℝ :=
  ∑' d : Bits, ∑ y : R, ‖φ y d‖^2

theorem on_support {I : Type} [DecidableEq I] (f : I → Bits) (xs : List I) (hn : xs.Nodup)
    (hi : Set.InjOn f (↑xs.toFinset : Set I)) (ψ : I → R → ℂ)
    (a : ℂ) (φ : R → Wave)
    (hφ : ∀ y d, φ y d = a * (xs.map fun p => ket (f p) (ψ p y)).sum d) :
    totalMass φ = ‖a‖^2 * ∑ p ∈ xs.toFinset, ∑ y : R, ‖ψ p y‖^2 := by
  classical
  have eval (y : R) (d : Bits) :
      φ y d = a * ∑ p ∈ xs.toFinset, ket (f p) (ψ p y) d := by
    rw [hφ,← List.sum_toFinset _ hn,Finset.sum_apply]
  unfold totalMass
  rw [tsum_eq_sum (s := xs.toFinset.image f),Finset.sum_image hi,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [eval,Finset.sum_eq_single_of_mem p hp]
    · simp [ket,mul_pow]
    · intro q hq hne
      have h : f p ≠ f q := fun e => hne (hi hp hq e).symm
      simp [ket,h]
  · intro d hd
    apply Finset.sum_eq_zero
    intro y _
    have zero : (∑ p ∈ xs.toFinset, ket (f p) (ψ p y) d) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have h : d ≠ f p := fun e => hd (Finset.mem_image.mpr ⟨p,hp,e.symm⟩)
      simp [ket,h]
    rw [eval,zero]
    simp

theorem ideal_inj (xs : List Input) (h : ∀ p ∈ xs, allowed p) :
    Set.InjOn ideal (↑xs.toFinset : Set Input) := by
  intro p hp q hq eq
  apply (injective (h q (List.mem_toFinset.mp hq)) (h p (List.mem_toFinset.mp hp))).mp
  simp [hit,eq]

theorem source_inj (xs : List Input) (h : ∀ p ∈ xs, allowed p) :
    Set.InjOn (fun p => (startState p).wire) (↑xs.toFinset : Set Input) := by
  intro p hp q hq eq
  apply ideal_inj xs h hp hq
  rw [← full_assignment p (h p (List.mem_toFinset.mp hp)),
      ← full_assignment q (h q (List.mem_toFinset.mp hq))]
  have e : startState p = startState q := by
    unfold startState basis
    rw [show word 25 (enc p.1) p.2 = word 25 (enc q.1) q.2 from eq]
  rw [finalState,finalState,e]

theorem primitive_mass (ψ : Input → R → ℂ) (xs : List Input)
    (hn : xs.Nodup) (h : ∀ p ∈ xs, allowed p) (r : Bits) (m : Bool) :
    totalMass (fun y => Physical.execute program r m (prepare ψ xs y)) =
      (1/2:ℝ)^2132 * totalMass (prepare ψ xs) := by
  have src := on_support _ xs hn (source_inj xs h) ψ 1 (prepare ψ xs)
    (by intro y d; rw [one_mul]; rfl)
  have dst := on_support _ xs hn (ideal_inj xs h) ψ factor
    (fun y => Physical.execute program r m (prepare ψ xs y))
    (fun y d => primitive_superposition ψ xs h r m d y)
  have norm : ‖factor‖^2 = (1/2:ℝ)^2132 :=
    record_probability.trans (congrArg (fun k : ℕ => (1/2:ℝ)^k) resources.2)
  rw [dst,src,norm,norm_one,one_pow,one_mul]

theorem probability_sum (n : ℕ) : (∑ _ : Fin n → Bool, (1/2:ℝ)^n) = 1 := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

theorem primitive_normalized (ψ : Input → R → ℂ) (xs : List Input)
    (hn : xs.Nodup) (h : ∀ p ∈ xs, allowed p)
    (hm : totalMass (prepare ψ xs) = 1) (m : Bool) :
    (∀ r : Bits, totalMass (fun y => Physical.execute program r m (prepare ψ xs y)) =
      (1/2:ℝ)^2132) ∧
    (∑ s : Fin 2132 → Bool, totalMass (fun y =>
      Physical.execute program (extendRecord s) m (prepare ψ xs y))) = 1 := by
  have each (r : Bits) := primitive_mass ψ xs hn h r m
  simp only [each,hm,mul_one,forall_const,true_and]
  exact probability_sum _

#print axioms primitive_mass
#print axioms primitive_normalized
end WideAtan
