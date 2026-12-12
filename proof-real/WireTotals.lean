import WireLength

/-! Closed, kernel-evaluated sizes for the arithmetic and the pruned
coefficient tree. Only the latter needs a reduction over the table rows. -/
namespace WideAtan
open Wires
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem arithmetic_sizes :
    sizes mirror = (119,418) ∧ sizes (back mirror) = (119,418) ∧
    sizes multiply = (3358,13962) ∧ sizes (back multiply) = (3358,13962) ∧
    sizes accumulate = (178,816) ∧ sizes addMagnitude = (188,500) := by
  simp only [fast_sizes]
  decide +kernel

set_option maxHeartbeats 0 in
theorem payload_sizes : listSizes 38 11 entries true = (26140,39543) := by
  decide +kernel

theorem lookup_sizes : sizes table = (26140,39543) := by
  rw [table,visit_size _ _ _ _ _ (by decide),
    show addr.reverse.length = 11 by decide,
    show (high ++ slopeReg).length = 38 by decide,
    size_list entry_cover]
  exact payload_sizes

theorem program_sizes : sizes circuit = (59600,109162) := by
  obtain ⟨m,n,p,q,a,g⟩ := arithmetic_sizes
  simp only [circuit,positive,sizes_add,lookup_sizes,m,n,p,q,a,g]
  rfl

#print axioms payload_sizes
#print axioms arithmetic_sizes
#print axioms program_sizes
end WideAtan
