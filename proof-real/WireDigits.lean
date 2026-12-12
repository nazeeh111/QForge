import WireAdd
import WireFold
import Recoding

/-! Each address bit selects one signed addition. High padding can be
dirty, and a digit uses its own complemented address bit as the carry. -/
namespace Wires
open QForge

def digitPrep (i : ℕ) (s : List ℕ) : Code := [.x i] ++ fan (some i) s

def digitStep (i : ℕ) (s r d : List ℕ) : Code :=
  digitPrep i s ++ wide (s++r) d i ++ back (digitPrep i s)

def codeWord (e : Bool) (x : ℤ) := if e then x else 8191-x

theorem combine (s r : List ℕ) (x z : ℤ) (hs : s.length = 13)
    (hx : 0 ≤ x ∧ x < 8192) :
    reg (s++r) (x + 8192*z) = reg s x + reg r z := by
  have ee : (2:ℤ)^s.length = 8192 := by rw [hs]; decide
  rw [← ee,reg_join,ee,Int.ediv_eq_zero_of_lt hx.1 hx.2,zero_add]

theorem digit_ok (i : ℕ) (s r d : List ℕ) (e : Bool) (B R y : ℤ)
    (hs : s.length = 13) (hr : r.length = 24) (hd : 0 < d.length ∧ d.length ≤ 37)
    (hb : 0 ≤ B ∧ B < 8192) :
    Flow (digitStep i s r d) (bit i e + reg s B + reg r R + reg d y)
      (bit i e + reg s B + reg r R + reg d (y + Recoding.digit B 8192 R (val e))) false := by
  let z := codeWord e B
  have hz : 0 ≤ z ∧ z < 8192 := by unfold z codeWord; split <;> omega
  have eq : reg s (flipWord (!e) B) = reg s z := by
    apply reg_eq
    rw [hs]
    cases e <;> simp [flipWord,z,codeWord]
    omega
  have h := fan_ok (some i) s (!e) B
  simp only [own,enable,eq] at h
  have a : Flow (digitPrep i s) (bit i e + reg s B) (reg s z + bit i (!e)) false :=
    ((Flow.x i e).frame (reg s B)).link h (by ac_rfl)
  have f := wide_ok (s++r) d i (z+8192*R) y (!e)
    (by rw [List.length_append, hs, hr]; omega) hd.1
  have ee : y + (z+8192*R) + val (!e) = y + Recoding.digit B 8192 R (val e) := by
    cases e <;> simp [z,codeWord,val,Recoding.digit] <;> ring
  rw [combine s r z R hs hz, ee] at f
  have g := a.frame (reg r R + reg d y)
  have k := a.rev.frame (reg r R + reg d (y + Recoding.digit B 8192 R (val e)))
  exact ((g.link f (by ac_rfl)).link k (by ac_rfl)).arrange (by ac_rfl) (by ac_rfl)

def digits (s r : List ℕ) : List ℕ → List ℕ → Code
  | i::is, a::ds => back (digitStep i s r (a::ds)) ++ digits s r is ds
  | _, _ => []

theorem digits_ok (s r is d : List ℕ) (B R y : ℤ) (u : ℕ)
    (hs : s.length = 13) (hr : r.length = 24) (hd : is.length ≤ d.length ∧ d.length ≤ 37)
    (hb : 0 ≤ B ∧ B < 8192) :
    Flow (digits s r is d) (reg is u + reg s B + reg r R + reg d y)
      (reg is u + reg s B + reg r R + reg d (y - Recoding.serial B 8192 R is.length u)) false := by
  induction is generalizing d y u with
  | nil =>
    simp only [List.length_nil,Recoding.serial,sub_zero]
    exact .skip _
  | cons i is ih =>
    cases d with
    | nil => simp at hd
    | cons a ds =>
      simp only [List.length_cons] at hd
      let z := y - Recoding.digit B 8192 R (u%2:ℕ)
      let t := Recoding.serial B 8192 R is.length (u/2)
      have f := (digit_ok i s r (a::ds) (low u) B R (y - Recoding.digit B 8192 R (val (low u))) hs hr
        (by simp only [List.length_cons]; omega) hb).rev.frame (reg is (u/2:ℕ))
      rw [sub_add_cancel, low_val, show (u:ℤ)%2 = ((u%2:ℕ):ℤ) by omega] at f
      have g := (ih ds (z/2) (u/2) (by omega)).frame (bit i (low u) + bit a (low z))
      have h0 : reg (a::ds) z = bit a (low z) + reg ds (z/2) := rfl
      have h1 : reg (a::ds) (z-2*t) = bit a (low z) + reg ds (z/2-t) := by
        have hh := reg_join [a] ds z (-t)
        simpa only [List.singleton_append, List.length_cons, List.length_nil, Nat.zero_add, pow_one,
          reg_single, mul_neg, sub_eq_add_neg] using hh
      have en : (u:ℤ)/2 = ((u/2:ℕ):ℤ) := by omega
      have et : y - Recoding.serial B 8192 R (i::is).length u = z-2*t := by
        rw [List.length_cons,Recoding.serial]
        unfold z t; ring
      rw [reg_cons i, en, et, h1]
      have both := f.link g (by rw [h0]; ac_rfl)
      exact both.arrange (by ac_rfl) (by ac_rfl)

def complement (reverse : Bool) (r : List ℕ) : Code :=
  if reverse then back (fan none r) else fan none r

theorem complement_ok (reverse : Bool) (r : List ℕ) (x : ℤ) :
    Flow (complement reverse r) (reg r x) (reg r (-1-x)) false := by
  have f := fan_ok none r false x
  have g := fan_ok none r false (-1-x)
  simp only [own,enable, add_zero, flipWord, if_true] at f g
  rw [show (-1:ℤ)-(-1-x) = x by ring] at g
  cases reverse
  · exact f
  · exact g.rev

def correction (reverse : Bool) (s r d : List ℕ) (c : ℕ) : Code :=
  complement reverse r ++ wide (s++r) d c ++ complement reverse r

theorem correction_ok (reverse : Bool) (s r d : List ℕ) (c : ℕ) (B R y : ℤ)
    (hs : s.length = 13) (hd : d.length = 13 + r.length)
    (hb : 0 ≤ B ∧ B < 8192) :
    Flow (correction reverse s r d c) (reg s B + reg r R + reg d y + bit c false)
      (reg s B + reg r R + reg d (y+(B-8192*(R+1))) + bit c false) false := by
  have f := complement_ok reverse r R
  have g := complement_ok reverse r (-1-R)
  rw [show (-1:ℤ)-(-1-R) = R by ring] at g
  have h := wide_ok (s++r) d c (B+8192*(-1-R)) y false (by simp [hs,hd]) (by omega)
  rw [combine s r B _ hs hb, show y+(B+8192*(-1-R))+val false = y+(B-8192*(R+1))
    by simp [val]; ring] at h
  have l := f.frame (reg s B + reg d y + bit c false)
  have r' := g.frame (reg s B + reg d (y+(B-8192*(R+1))) + bit c false)
  exact ((l.link h (by ac_rfl)).link r' (by ac_rfl)).arrange (by ac_rfl) (by ac_rfl)

#print axioms digits_ok
#print axioms correction_ok
end Wires
