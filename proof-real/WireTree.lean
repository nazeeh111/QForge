import WireFold
import WireRipple

/-! A measured carry chain with precisely one clean target per source bit.
The proof includes the inverse product guards along the return path. -/
namespace Wires
open QForge

def cin : Option ℕ → Bool → Bool
  | none, _ => false
  | some _, w => w

def start (c : Option ℕ) (a b t : ℕ) : Code :=
  match c with
  | none => [.make a b t]
  | some i => [.cx i a, .cx i b, .make a b t, .cx i t]

def finish (c : Option ℕ) (a b t : ℕ) : Code :=
  match c with
  | none => [.erase a b t, .cx a b]
  | some i => [.cx i t, .erase a b t, .cx i a, .cx a b]

def mid (c : Option ℕ) (a b t : ℕ) (u v w : Bool) : Bag :=
  bit a (u ^^ cin c w) + bit b (v ^^ cin c w) + own c w + bit t (gen u v (cin c w))

theorem majority (u v w : Bool) : (((u ^^ w) && (v ^^ w)) ^^ w) = gen u v w := by
  cases u <;> cases v <;> cases w <;> rfl

theorem start_ok (c : Option ℕ) (a b t : ℕ) (u v w : Bool) :
    Flow (start c a b t) (bit a u + bit b v + own c w + bit t false) (mid c a b t u v w) false := by
  unfold mid
  cases c with
  | none =>
    simp only [cin,own,add_zero,Bool.xor_false, ← majority]
    exact (Flow.make a b t u v).arrange (by ac_rfl) (by ac_rfl)
  | some i =>
    simp only [cin,own]
    have f := (Flow.cx i a w u).frame (bit b v + bit t false)
    have g := (Flow.cx i b w v).frame (bit a (u ^^ w) + bit t false)
    have h := (Flow.make a b t (u ^^ w) (v ^^ w)).frame (bit i w)
    have l := (Flow.cx i t w ((u ^^ w) && (v ^^ w))).frame
      (bit a (u ^^ w) + bit b (v ^^ w))
    rw [majority] at l
    exact ((f.link g (by ac_rfl)).link (h.link l (by ac_rfl)) (by ac_rfl)).arrange
      (by ac_rfl) (by ac_rfl)

theorem finish_ok (c : Option ℕ) (a b t : ℕ) (u v w : Bool) :
    Flow (finish c a b t) (mid c a b t u v w)
      (bit a u + bit b ((v ^^ u) ^^ cin c w) + own c w + bit t false) false := by
  unfold mid
  cases c with
  | none =>
    simp only [cin,own,add_zero,Bool.xor_false, ← majority]
    have f := Flow.erase a b t u v
    have g := (Flow.cx a b u v).frame (bit t false)
    exact (f.link g (by ac_rfl)).arrange (by ac_rfl) (by ac_rfl)
  | some i =>
    simp only [cin,own]
    have f := (Flow.cx i t w (gen u v w)).frame (bit a (u ^^ w) + bit b (v ^^ w))
    rw [show (gen u v w ^^ w) = ((u ^^ w) && (v ^^ w)) by
      rw [← majority, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]] at f
    have g := (Flow.erase a b t (u ^^ w) (v ^^ w)).frame (bit i w)
    have h := (Flow.cx i a w (u ^^ w)).frame (bit b (v ^^ w) + bit t false)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h
    have l := (Flow.cx a b u (v ^^ w)).frame (bit i w + bit t false)
    rw [Bool.xor_assoc, Bool.xor_comm w u, ← Bool.xor_assoc] at l
    exact ((f.link g (by ac_rfl)).link (h.link l (by ac_rfl)) (by ac_rfl)).arrange
      (by ac_rfl) (by ac_rfl)

def tree : List ℕ → List ℕ → List ℕ → Option ℕ → Code
  | [], b::_, _, some i => [.cx i b]
  | a::s, b::d, t::ts, c => start c a b t ++ tree s d ts (some t) ++ finish c a b t
  | _, _, _, _ => []

theorem tree_ok (s d ts : List ℕ) (c : Option ℕ) (w : Bool) (x y : ℤ)
    (hn : d.length = s.length+1) (ht : ts.length = s.length)
    (hx : 0 ≤ x ∧ x < 2^s.length) :
    Flow (tree s d ts c) (reg s x + reg d y + reg ts 0 + own c w)
      (reg s x + reg d (x+y+val (cin c w)) + reg ts 0 + own c w) false := by
  induction s generalizing d ts c w x y with
  | nil =>
    obtain rfl : x = 0 := by simp only [List.length_nil,pow_zero] at hx; omega
    obtain rfl : ts = [] := List.length_eq_zero_iff.mp ht
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hn
    simp only [reg_nil,zero_add,add_zero,reg_single,low_add,low_bit]
    cases c with
    | none => simp only [cin, Bool.xor_false]; exact .skip _
    | some i => exact .cx i b w (low y)
  | cons a s ih =>
    cases d with
    | nil => simp at hn
    | cons b d =>
      cases ts with
      | nil => simp at ht
      | cons t ts =>
        simp only [List.length_cons, Nat.succ.injEq] at hn ht
        rw [List.length_cons, pow_succ'] at hx
        let u := low x
        let v := low y
        let e := cin c w
        have f := (start_ok c a b t u v w).frame
          (reg s (x/2) + reg d (y/2) + reg ts 0)
        have g := (ih d ts (some t) (gen u v e) (x/2) (y/2) hn ht (by omega)).frame
          (bit a (u ^^ e) + bit b (v ^^ e) + own c w)
        have k := (finish_ok c a b t u v w).frame
          (reg s (x/2) + reg d (x/2+y/2+val (gen u v e)) + reg ts 0)
        simp only [mid,u,v,e] at f k
        simp only [u,v,e, show ∀ z : Bool, cin (some t) z = z from fun _ => rfl,
          show ∀ z : Bool, own (some t) z = bit t z from fun _ => rfl] at g
        have r := (f.link g (by ac_rfl)).link k (by ac_rfl)
        rw [reg_cons, reg_cons, reg_cons t, reg_cons b _ (x+y+_), (add_lane _ _ _).1,
          (add_lane _ _ _).2, show low 0 = false by decide, show (0:ℤ)/2 = 0 by decide]
        exact r.arrange (by ac_rfl) (by ac_rfl)

#print axioms tree_ok
end Wires
