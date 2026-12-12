import WireLogic

/-! The Cuccaro majority and unmajority pair with exact relative signs.
The middle circuit preserves its incoming carry. This makes the two phase
exponents equal, even when that carry was borrowed from the output. -/
namespace Wires
open QForge

def maj (a b c : ℕ) : Code := [.cx a b, .cx a c, .r0 b c a]
def uma (a b c : ℕ) : Code := [.r1 b c a, .cx a c, .cx c b]
def gen (u v w : Bool) := u ^^ ((v ^^ u) && (w ^^ u))
def parity (u v w : Bool) := (v ^^ u) && (w ^^ u) && u

theorem maj_ok (a b c : ℕ) (u v w : Bool) :
    Flow (maj a b c) (bit a u + bit b v + bit c w)
      (bit a (gen u v w) + bit b (v ^^ u) + bit c (w ^^ u)) (parity u v w) := by
  have l := (Flow.cx a b u v).frame (bit c w)
  have r := (Flow.cx a c u w).frame (bit b (v ^^ u))
  have f := (l.link r (by ac_rfl)).link (Flow.r0 b c a (v ^^ u) (w ^^ u) u) (by ac_rfl)
  unfold gen parity
  simp only [Bool.false_xor] at f
  exact f.arrange (by ac_rfl) (by ac_rfl)

theorem uma_ok (a b c : ℕ) (u v w : Bool) :
    Flow (uma a b c) (bit a (gen u v w) + bit b (v ^^ u) + bit c (w ^^ u))
      (bit a u + bit b ((v ^^ u) ^^ w) + bit c w) (parity u v w) := by
  have g := Flow.r1 b c a (v ^^ u) (w ^^ u) (gen u v w)
  have eg : (gen u v w ^^ ((v ^^ u) && (w ^^ u))) = u := by
    simp [gen]
  have ep : ((v ^^ u) && (w ^^ u) && !gen u v w) = parity u v w := by
    cases u <;> cases v <;> cases w <;> rfl
  rw [eg, ep] at g
  have l := (Flow.cx a c u (w ^^ u)).frame (bit b (v ^^ u))
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at l
  have r := (Flow.cx c b w (v ^^ u)).frame (bit a u)
  have f := (g.link l (by ac_rfl)).link r (by ac_rfl)
  simp only [Bool.xor_false] at f
  exact f.arrange (by ac_rfl) (by ac_rfl)

def ripple : List ℕ → List ℕ → ℕ → Code
  | [], b::_, c => [.cx c b]
  | a::s, b::d, c => maj a b c ++ ripple s d a ++ uma a b c
  | _, [], _ => []

theorem carry_value (u v w : Bool) :
    val (gen u v w) = (val u + val v + val w)/2 := by
  cases u <;> cases v <;> cases w <;> decide

theorem add_lane (x y : ℤ) (w : Bool) :
    low (x+y+val w) = ((low y ^^ low x) ^^ w) ∧
    (x+y+val w)/2 = x/2 + y/2 + val (gen (low x) (low y) w) := by
  constructor
  · rw [low_add, low_add, low_bit, Bool.xor_comm (low x)]
  · rw [carry_value, low_val, low_val]
    omega

theorem ripple_ok (s d : List ℕ) (c : ℕ) (x y : ℤ) (w : Bool)
    (hn : d.length = s.length + 1) (hx : 0 ≤ x ∧ x < 2^s.length) :
    Flow (ripple s d c) (reg s x + reg d y + bit c w)
      (reg s x + reg d (x+y+val w) + bit c w) false := by
  induction s generalizing d c x y w with
  | nil =>
    obtain rfl : x = 0 := by simp only [List.length_nil, pow_zero] at hx; omega
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hn
    simp only [reg_nil, zero_add, reg_single, low_add, low_bit]
    exact .cx c b w (low y)
  | cons a s ih =>
    cases d with
    | nil => simp at hn
    | cons b d =>
      simp only [List.length_cons, Nat.succ.injEq] at hn
      rw [List.length_cons, pow_succ'] at hx
      have m := ih d a (x/2) (y/2) (gen (low x) (low y) w) hn (by omega)
      have l := (maj_ok a b c (low x) (low y) w).frame (reg s (x/2) + reg d (y/2))
      have k := m.frame (bit b (low y ^^ low x) + bit c (w ^^ low x))
      have r := (uma_ok a b c (low x) (low y) w).frame
        (reg s (x/2) + reg d (x/2 + y/2 + val (gen (low x) (low y) w)))
      have f := (l.link k (by ac_rfl)).link r (by ac_rfl)
      simp only [Bool.xor_false, Bool.xor_self] at f
      rw [ripple, reg_cons, reg_cons, reg_cons, (add_lane x y w).1, (add_lane x y w).2]
      exact f.arrange (by ac_rfl) (by ac_rfl)

#print axioms ripple_ok
end Wires
