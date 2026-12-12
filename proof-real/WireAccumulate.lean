import WireMultiply

/-! Sign extension through a correction on the three top output bits.
This addition borrows small prefixes of the input and restores both. -/
namespace WideAtan
open QForge Wires Recoding
set_option maxHeartbeats 1600000

def accState (v b a : ℤ) : Bag :=
  reg mag v + reg acc b + reg prodReg a + bit 99 false

theorem extend_22 (r : ℤ) (hr : 0 ≤ r ∧ r < 68719476736) :
    extend r = r/16384 - 4194304*(r/34359738368) := by
  unfold extend
  omega

theorem addPositive (v b r : ℤ) (hr : 0 ≤ r ∧ r < 68719476736) :
    Flow (padded (List.range' 64 22) [25,26] acc 99)
      (accState v b r) (accState v (b+r/16384) r) false := by
  have inSplit : reg mag v = reg [25,26] v + reg (List.range' 27 22) (v/4) :=
    cut [25,26] (List.range' 27 22) 4 (by decide) v
  have productSplit : reg prodReg r =
      reg (List.range' 50 14) r + reg (List.range' 64 22) (r/16384) :=
    cut (List.range' 50 14) (List.range' 64 22) 16384 (by decide) r
  have h := padded_ok (List.range' 64 22) [25,26] acc 99 (r/16384) v b
    (by decide) (by rw [show (2:ℤ)^(List.range' 64 22).length = 4194304 by decide]; omega)
  unfold accState
  rw [inSplit, productSplit]
  exact (h.frame (reg (List.range' 27 22) (v/4) + reg (List.range' 50 14) r)).arrange
    (by ac_rfl) (by ac_rfl)

theorem addSign (v b r : ℤ) (hr : 0 ≤ r ∧ r < 68719476736) :
    Flow (back (padded [85] [25] [22,23,24] 99))
      (accState v b r) (accState v (b-4194304*(r/34359738368)) r) false := by
  let e := r/34359738368
  have inSplit : reg mag v = reg [25] v + reg (List.range' 26 23) (v/2) :=
    cut [25] (List.range' 26 23) 2 (by decide) v
  have productSplit : reg prodReg r =
      reg (List.range' 50 35) r + reg [85] e :=
    cut (List.range' 50 35) [85] 34359738368 (by decide) r
  have accSplit : reg acc b = reg (List.range 22) b + reg [22,23,24] (b/4194304) :=
    cut (List.range 22) [22,23,24] 4194304 (by decide) b
  have outSplit : reg acc (b-4194304*(r/34359738368)) =
      reg (List.range 22) b + reg [22,23,24] (b/4194304-e) := by
    have hh := reg_join (List.range 22) [22,23,24] b (-e)
    rw [show (2:ℤ)^(List.range 22).length = 4194304 by decide, mul_neg,
      ← sub_eq_add_neg, ← sub_eq_add_neg] at hh
    exact hh
  have h := (padded_ok [85] [25] [22,23,24] 99 e v (b/4194304-e)
    (by decide) (by change 0 ≤ e ∧ e < 2; unfold e; omega)).rev
  rw [sub_add_cancel] at h
  unfold accState
  rw [inSplit,productSplit,accSplit,outSplit]
  exact (h.frame (reg (List.range' 26 23) (v/2) + reg (List.range' 50 35) r +
    reg (List.range 22) b)).arrange (by ac_rfl) (by ac_rfl)

theorem accumulate_ok (v b a : ℤ) :
    Flow accumulate (accState v b a) (accState v (b+extend a) a) false := by
  let r := a % 68719476736
  have hr : 0 ≤ r ∧ r < 68719476736 := by unfold r; omega
  have ar : reg prodReg a = reg prodReg r := (reg_mod prodReg a).symm
  have er : extend a = extend r := by unfold extend r; rw [Int.emod_emod]
  have both := (addPositive v b r hr).seq (addSign v (b+r/16384) r hr)
  rw [add_sub_assoc, ← extend_22 r hr] at both
  unfold accState at both ⊢
  rw [ar,er]
  exact both

#print axioms accumulate_ok
end WideAtan
