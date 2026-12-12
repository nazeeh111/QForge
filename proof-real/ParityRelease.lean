import ParityAction
import ParitySummary
import ParityKernel

/-! The complete set of changed intervals, in order. The same intervening
maps are allowed on both sides. They include every unchanged instruction,
the two Hadamards around a parity section, or the operation that writes
the classical register before a conditional correction. -/
namespace Parity

theorem release_equivalence (context : ℕ → State R C → State R C) (v : State R C) :
    interleave Item.left context changes 0 v = interleave Item.right context changes 0 v :=
  composition checked context 0 v

theorem release_phase_counts (i : Item) (h : i ∈ changes) :
    i.left.reverse.countP plusT = i.right.reverse.countP plusT ∧
    i.left.reverse.countP minusT = i.right.reverse.countP minusT :=
  phase_counts (f := i.left) (g := i.right) (List.all_eq_true.mp checked i h)

#print axioms release_equivalence
#print axioms release_phase_counts
end Parity
