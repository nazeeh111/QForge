import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The segment multiplier borrows both a low bit of the accumulator and a high
padding word. Its cancellation law is independent of their contents. These
identities are stated for integer translations. The BDD checker separately
establishes the individual bit-level translations of the submitted circuit.
-/
namespace Recoding

/-- Select the slope or its complement plus one. R is the borrowed high
word, T is the radix of the slope register. -/
def digit (B T R e : ℤ) : ℤ := T*R + e*B + (1-e)*(T-B)

def serial (B T R : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | d+1, u => digit B T R (u%2:ℕ) + 2*serial B T R d (u/2)

theorem serial_sum (B T R : ℤ) (d u : ℕ) (hu : u < 2^d) :
    serial B T R d u =
      (2*(u:ℤ)-(2^d-1))*B + T*((2^d-1)*(R+1)-u) := by
  induction d generalizing u with
  | zero =>
    have hz : u = 0 := by simpa using hu
    simp [hz, serial]
  | succ d ih =>
    rw [pow_succ] at hu
    rw [serial, ih (u/2) (by omega), pow_succ, digit]
    have eq : (u:ℤ) = ((u%2:ℕ):ℤ)+2*((u/2:ℕ):ℤ) := by omega
    conv_rhs => rw [eq]
    ring

/-- The two constant shifts and one copy of the low address cancel all
padding contributions, including the carry introduced by complementation. -/
def adjusted (B T R : ℤ) (d u : ℕ) : ℤ :=
  serial B T R d u + 2^d*(B-T*(R+1)) - (B-T*(R+1)) + T*u

theorem cancel (B T R : ℤ) (d u : ℕ) (hu : u < 2^d) :
    adjusted B T R d u = 2*(u:ℤ)*B := by
  rw [adjusted, serial_sum B T R d u hu]
  ring

/-- Even translation conserves the borrowed low bit. On the way back
the output and both borrowed values can differ from their initial values. -/
theorem restore (B T R R' z low low' : ℤ) (hl : 0 ≤ low ∧ low ≤ 1)
    (hl' : 0 ≤ low' ∧ low' ≤ 1) (u : ℕ) (hu : u < 8192) :
    (2*z+low-adjusted B T R 13 u) % 137438953472 =
      2*((z-(u:ℤ)*B) % 68719476736)+low ∧
    (2*((z-(u:ℤ)*B) % 68719476736)+low'+adjusted B T R' 13 u) % 137438953472 =
      2*(z % 68719476736)+low' := by
  rw [cancel B T R 13 u hu, cancel B T R' 13 u hu, mul_assoc]
  omega

def extend (a : ℤ) := ((a % 68719476736)/16384 + 2097152) % 4194304 - 2097152

theorem sign_extend (a : ℤ) (h : -34359738368 ≤ a ∧ a < 34359738368) :
    extend a = a/16384 := by
  unfold extend
  omega

theorem residual (x u c b : ℤ)
    (h : -34359738368 ≤ 2048*(c-8*x)-u*(16384-b) ∧
      2048*(c-8*x)-u*(16384-b) < 34359738368) :
    extend (2048*(c-8*x)-u*(16384-b)) + (x+u) = (2048*c+u*b)/16384 := by
  rw [sign_extend _ h,
      show 2048*(c-8*x)-u*(16384-b) = 2048*c+u*b-16384*(x+u) by ring]
  omega

/-- Conjugating by bitwise complement subtracts the certified magnitude.
The accumulator is unrestricted and overflow is modular. -/
theorem reflect (b z : ℤ) :
    (33554431 - ((33554431 - b + z) % 33554432)) = (b-z) % 33554432 := by
  omega

end Recoding
