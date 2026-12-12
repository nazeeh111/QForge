import ParityCheck

/-! Discriminating tests. In each pair below the wrong phase or output
bit is detected by reducing the very same predicate. -/
namespace Parity
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000

theorem probes :
    check [.t 70] [.tdg 70] = false ∧
    check [.cz 0 99] [.cz 0 98] = false ∧
    check [.x 75, .z 75, .x 75] [.z 75] = false ∧
    check [.cx 55 54, .cx 55 54] [] = true ∧
    check [.cx 54 55, .cx 55 54] [] = false ∧
    check [.t 54, .tdg 55, .t 55] [.t 55, .t 54, .tdg 55] = true := by
  decide +kernel

#print axioms probes
end Parity
