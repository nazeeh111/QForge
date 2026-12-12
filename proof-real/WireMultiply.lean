import WireRegisters

/-!
The first multiplier pass subtracts one digit at a time. Its two slope
corrections use different prefixes of the same live padding register.
The last correction uses the address and borrows a ten-bit suffix adder.
-/
namespace WideAtan
open QForge Wires Recoding
set_option maxHeartbeats 1500000

theorem cut (l r : List ℕ) (n : ℤ) (h : (2:ℤ)^l.length = n) (x : ℤ) :
    reg (l++r) x = reg l x + reg r (x/n) := by rw [reg_append, h]

theorem ext_sub (z m : ℤ) :
    reg ext (z - 8192*m) = reg bottom z + reg topDst (z/8192 - m) := by
  have g := reg_join bottom topDst z (-m)
  rw [show (2:ℤ)^bottom.length = 8192 by decide, mul_neg, ← sub_eq_add_neg,
    ← sub_eq_add_neg] at g
  exact g

theorem ext_cut (z : ℤ) :
    reg ext z = reg bottom z + reg topDst (z/8192) :=
  cut bottom topDst 8192 (by decide) z

theorem highCorrection (B R z : ℤ) (hb : 0 ≤ B ∧ B < 8192) :
    Flow (back (correction false slopeReg (List.range 11) topDst 99))
      (reg slopeReg B + reg borrowed R + reg ext z + bit 99 false)
      (reg slopeReg B + reg borrowed R + reg ext (z-8192*(B-8192*(R+1))) + bit 99 false) false := by
  have h := (correction_ok false slopeReg (List.range 11) topDst 99 B R
    (z/8192 - (B-8192*(R+1))) (by decide) (by decide) hb).rev
  rw [sub_add_cancel] at h
  have hr : reg borrowed R = reg (List.range 11) R + reg (List.range' 11 13) (R/2048) :=
    cut (List.range 11) (List.range' 11 13) 2048 (by decide) R
  rw [ext_sub, ext_cut z, hr]
  exact (h.frame (reg bottom z + reg (List.range' 11 13) (R/2048))).arrange
    (by ac_rfl) (by ac_rfl)

theorem addressCorrection (u : ℕ) (R z : ℤ) (hu : u < 8192) :
    Flow (back (padded offs (List.range 10) topDst 99))
      (reg offs u + reg borrowed R + reg ext z + bit 99 false)
      (reg offs u + reg borrowed R + reg ext (z-8192*u) + bit 99 false) false := by
  have h := (padded_ok offs (List.range 10) topDst 99 u R (z/8192-u) (by decide)
    (by rw [show offs.length = 13 by decide]; omega)).rev
  rw [sub_add_cancel] at h
  have hr : reg borrowed R = reg (List.range 10) R + reg (List.range' 10 14) (R/1024) :=
    cut (List.range 10) (List.range' 10 14) 1024 (by decide) R
  rw [ext_sub, ext_cut z, hr]
  exact (h.frame (reg bottom z + reg (List.range' 10 14) (R/1024))).arrange
    (by ac_rfl) (by ac_rfl)

def multiplierState (u : ℕ) (B R z : ℤ) : Bag :=
  reg offs u + reg slopeReg B + reg borrowed R + reg ext z + bit 99 false

theorem multiply_ok (u : ℕ) (B R z : ℤ) (hu : u < 8192) (hb : 0 ≤ B ∧ B < 8192) :
    Flow multiply (multiplierState u B R z)
      (multiplierState u B R (z - adjusted B 8192 R 13 u)) false := by
  let m := B - 8192*(R+1)
  let a := z - serial B 8192 R 13 u
  have f := (digits_ok slopeReg borrowed offs ext B R z u
    (by decide) (by decide) (by decide) hb).frame (bit 99 false)
  rw [show offs.length = 13 by decide] at f
  have g := (highCorrection B R a hb).frame (reg offs u)
  have h := (correction_ok true slopeReg borrowed ext 99 B R (a-8192*m)
    (by decide) (by decide) hb).frame (reg offs u)
  have k := (addressCorrection u R (a-8192*m+m) hu).frame (reg slopeReg B)
  have eq : z - adjusted B 8192 R 13 u = a-8192*m+m-8192*u := by
    unfold a m adjusted
    ring
  unfold multiplierState
  rw [eq]
  have first := f.link g (by unfold a; ac_rfl)
  have both := (first.link h (by unfold m; ac_rfl)).link k (by unfold m; ac_rfl)
  exact both.arrange rfl (by ac_rfl)

#print axioms multiply_ok
end WideAtan
