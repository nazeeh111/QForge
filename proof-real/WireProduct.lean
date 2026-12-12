import WireAccumulate

/-!
Interface between a packed physical layout and signed integer arithmetic.
The borrowed low bit has a different value on the return pass in general.
The proof of subtraction is universally quantified over that bit and the
other 24 accumulator bits. The inverse can therefore use the new output.
-/
namespace WideAtan
open QForge Wires Recoding
set_option maxHeartbeats 1800000

def loaded (v : ℕ) (b a B : ℤ) : Bag :=
  reg mag v + reg acc b + reg prodReg a + reg slopeReg B + bit 99 false

def joined (a b : ℤ) := 2*a + val (low (b/16777216))

theorem loaded_cut (v : ℕ) (b a B : ℤ) :
    loaded v b a B = multiplierState (v%8192) B b (joined a b) + reg addr (v/8192:ℕ) := by
  have iv : reg mag v = reg offs (v%8192:ℕ) + reg addr (v/8192:ℕ) := by
    have h : reg mag v = reg offs v + reg addr ((v:ℤ)/8192) :=
      cut offs addr 8192 (by decide) v
    rw [h, ← reg_mod offs, show (2:ℤ)^offs.length = 8192 by decide,
      show (v:ℤ)%8192 = ((v%8192:ℕ):ℤ) by omega,
      show (v:ℤ)/8192 = ((v/8192:ℕ):ℤ) by omega]
  have ib : reg acc b = reg borrowed b + bit 24 (low (b/16777216)) := by
    have h := cut borrowed [24] 16777216 (by decide) b
    rw [reg_single] at h
    exact h
  have ie : reg ext (joined a b) = bit 24 (low (b/16777216)) + reg prodReg a := by
    rw [ext,reg_cons,joined]
    generalize low (b/16777216) = e
    have l : low (2*a+val e) = e := by
      cases e <;> simp [low,val]
    have d : (2*a+val e)/2 = a := by
      cases e <;> simp [val]
      omega
    rw [l,d]
  unfold loaded multiplierState
  rw [iv,ib,ie]
  ac_rfl

theorem subtract_product (v : ℕ) (b a B : ℤ) (hb : 0 ≤ B ∧ B < 8192) :
    Flow multiply (loaded v b a B) (loaded v b (a-(v%8192:ℕ)*B) B) false := by
  have hu : v%8192 < 8192 := by omega
  have f := (multiply_ok (v%8192) B b (joined a b) hu hb).frame (reg addr (v/8192:ℕ))
  rw [cancel _ _ _ 13 (v%8192) (by simpa using hu),
    show joined a b - 2*(v%8192:ℕ)*B = joined (a-(v%8192:ℕ)*B) b by unfold joined; ring] at f
  rw [loaded_cut,loaded_cut]
  exact f

def middle : Code := multiply ++ accumulate ++ back multiply

theorem middle_ok (v : ℕ) (b a B : ℤ) (hb : 0 ≤ B ∧ B < 8192) :
    Flow middle (loaded v b a B) (loaded v (b+extend (a-(v%8192:ℕ)*B)) a B) false := by
  have f := subtract_product v b a B hb
  have g := (accumulate_ok v b (a-(v%8192:ℕ)*B)).frame (reg slopeReg B)
  have h := (subtract_product v (b+extend (a-(v%8192:ℕ)*B)) a B hb).rev
  unfold loaded at f h
  unfold accState at g
  exact (f.link g (by ac_rfl)).link h (by ac_rfl)

#print axioms middle_ok
end WideAtan
