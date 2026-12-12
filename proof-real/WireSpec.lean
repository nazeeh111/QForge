import WireCoherent

/-!
An end-to-end statement at the public interface, without any reference
to intermediate registers, a rounding scheme or the optimizer. The same
integer z witnesses all output accumulators and all measurement records.
-/
namespace WideAtan
open QForge

theorem implements_arctangent :
    circuit.all (Gate.legal 100) = true ∧
    ∀ x : ℤ, -8388608 ≤ x → x ≤ 8388608 →
    ∃ z : ℤ, (-16777216 ≤ z ∧ z < 16777216) ∧
      |(z:ℝ)/8388608 - Real.arctan ((x:ℝ)/8388608)| ≤ 1/8000000 ∧
      ∀ b : ℕ, b < 33554432 →
      let input := basis 25 (x%33554432).toNat b
      let output := word 25 (x%33554432).toNat ((b+(z%33554432).toNat)%33554432)
      Valid 100 (run scalar circuit input) output ∧
      ∀ outcomes : ℕ → Bool,
      Branch.Evolves circuit input.wire (run scalar circuit input).wire outcomes
        ((1/LocalGates.hden)^(circuit.map Gate.measures).sum) := by
  refine ⟨legal, ?_⟩
  intro x lo hi
  have hx := And.intro lo hi
  refine ⟨AtanChord.signedCode CheckedAtan.coefficients x,
    range_ok x hx, CheckedAtan.signed_grid x hx, ?_⟩
  intro b hb
  refine ⟨circuit_correct x b hx hb,?_⟩
  intro outcomes
  have h := (exact_branch (x,b) ⟨hx,hb⟩ outcomes).1
  rw [coefficient_ok (x,b) ⟨hx,hb⟩] at h
  exact h

#print axioms implements_arctangent
end WideAtan
