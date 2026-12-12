import WireBasis
import WireMultiply

/-! The first and last gates act on the sign and the clean workspace.
The sign is absent from the internal address and is preserved by framing. -/
namespace WideAtan
open Wires
set_option maxHeartbeats 1500000

def clean (v : ℕ) (b : ℤ) := reg mag v + reg acc b + reg aux 0
def sign (x : ℤ) : Bool := decide (x < 0)

theorem mirror_ok (x b : ℤ) (hx : -8388608 ≤ x ∧ x ≤ 8388608) :
    Flow mirror (initial x b)
      (clean x.natAbs (flipWord (sign x) b) + bit 49 (sign x)) false := by
  have hs : low (x/16777216) = sign x := by
    apply Bool.eq_iff_iff.mpr
    simp [low,sign]
    omega
  have hm : negIf (sign x) x = (x.natAbs:ℤ) := by
    unfold negIf sign
    simp only [decide_eq_true_eq]
    split <;> omega
  have hd : reg data x = reg mag x + bit 49 (sign x) := by
    have t := cut mag [49] 16777216 (by decide) x
    rw [reg_single,hs] at t
    exact t
  have ha : reg aux 0 = reg (List.range' 50 23) 0 + reg (List.range' 73 27) 0 := by
    have t := reg_append (List.range' 50 23) (List.range' 73 27) 0
    rw [Int.zero_ediv] at t
    exact t
  have f := (reflect_ok mag acc (List.range' 50 23) 49 (sign x) x b
    (by decide)).frame (reg (List.range' 73 27) 0)
  rw [hm] at f
  unfold initial clean
  rw [hd,ha]
  exact f.arrange (by ac_rfl) (by ac_rfl)

theorem addMagnitude_ok (v : ℕ) (b : ℤ) (hv : v ≤ 8388608) :
    Flow addMagnitude (clean v b) (clean v (b+v)) false := by
  have ha : reg aux 0 = reg (List.range' 50 24) 0 + reg (List.range' 74 26) 0 := by
    have t := reg_append (List.range' 50 24) (List.range' 74 26) 0
    rw [Int.zero_ediv] at t
    exact t
  have f := (tree_ok mag acc (List.range' 50 24) none false v b (by decide) (by decide)
    (by rw [show mag.length = 24 by decide]; omega)).frame (reg (List.range' 74 26) 0)
  simp only [own,cin, val, Bool.false_eq_true, ↓reduceIte, add_zero] at f
  rw [add_comm (v:ℤ) b] at f
  unfold clean
  rw [ha]
  exact f.arrange (by ac_rfl) (by ac_rfl)

#print axioms mirror_ok
#print axioms addMagnitude_ok
end WideAtan
