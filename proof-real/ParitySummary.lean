import ParityData
import ParityCost

/-! Actual count changes in the differing intervals. All other lines
are identical between the two program texts. -/
namespace Parity
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem change_count : changes.length = 532 := by decide +kernel

theorem sizes_verified :
    sizes Item.sizeA false changes = 37601 ∧ sizes Item.sizeB false changes = 29063 ∧
    sizes Item.sizeA true changes = 13952 ∧ sizes Item.sizeB true changes = 10695 := by
  decide +kernel

theorem interval_counts :
    count Item.left false changes = 37601 ∧ count Item.right false changes = 29063 ∧
    count Item.left true changes = 13952 ∧ count Item.right true changes = 10695 := by
  simp only [left_count,right_count]
  exact sizes_verified

#print axioms interval_counts
end Parity
