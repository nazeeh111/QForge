import WireTotals
import PrimitiveOracle

/-! Relate the actual instruction list to the separately evaluated cost
recurrences. A conditional instruction is counted on the branch on which
all corrections run, whether or not its operands are changed. -/
namespace WideAtan
open QForge Physical LocalGates
set_option maxHeartbeats 2000000

theorem expansion_size (gs : List Gate) :
    (primitives gs).length = (gs.map sizeOfGate).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have e : (expand g).length = sizeOfGate g := by
      cases g <;> simp [expand,Physical.unitary,gates,sizeOfGate]
    change (expand g ++ primitives gs).length = _
    rw [List.length_append,e,ih,List.map_cons,List.sum_cons]

theorem length_projection (gs : List Gate) (l r : ℕ) (e : sizes gs = (l,r)) :
    gs.length = l ∧ (primitives gs).length = r := by
  unfold sizes at e
  have h := Prod.mk.inj e
  exact ⟨h.1,(expansion_size gs).trans h.2⟩

theorem exact_lengths : circuit.length = 59600 ∧ program.length = 109162 :=
  length_projection circuit 59600 109162 program_sizes

/-- Every count is a property of the same physical program used in the
amplitude and trace theorems. -/
theorem primitive_resources :
    program.all (valid 100) = true ∧ program.length = 109162 ∧
    total tCost program = 16472 ∧ total measured program = 2132 ∧
    total conditional program = 4264 :=
  ⟨primitive_valid,exact_lengths.2,primitive_charges⟩

#print axioms primitive_resources
end WideAtan
