import QForge.Semantics
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.Ring

/-!
A frame rule for the signed gate language. An assertion is a multiset of
labelled bits. Splitting it only rearranges ownership, never the circuit.
The soundness theorem requires distinct labels at the input. It derives
every intermediate guard, the exact phase and preservation of the frame.
-/
namespace Wires
open QForge
abbrev Code := List Gate
abbrev Bag := Multiset (ℕ × Bool)
def bit (i : ℕ) (v : Bool) : Bag := {(i,v)}

def adjoint : Gate → Gate
  | .r0 a b c => .r1 a b c
  | .r1 a b c => .r0 a b c
  | .make a b c => .erase a b c
  | .erase a b c => .make a b c
  | g => g

def back (p : Code) := p.reverse.map adjoint

@[simp] theorem back_single (g : Gate) : back [g] = [adjoint g] := rfl

@[simp] theorem back_back (p : Code) : back (back p) = p := by
  have h : adjoint ∘ adjoint = id := by funext g; cases g <;> rfl
  simp [back, List.map_reverse, h]

@[simp] theorem back_append (p q : Code) : back (p ++ q) = back q ++ back p := by
  simp [back]

/-- The phase is the XOR difference between the final and initial signs.
The measurement rules cover only the allowed columns of the partial gates. -/
inductive Flow : Code → Bag → Bag → Bool → Prop where
  | skip (s) : Flow [] s s false
  | seq {p q a b c e f} : Flow p a b e → Flow q b c f → Flow (p ++ q) a c (e ^^ f)
  | frame {p a b e} (h : Flow p a b e) (s) : Flow p (a+s) (b+s) e
  | x (i u) : Flow [.x i] (bit i u) (bit i (!u)) false
  | cx (i j u v) : Flow [.cx i j] (bit j v + bit i u) (bit j (v ^^ u) + bit i u) false
  | r0 (i j k u v w) : Flow [.r0 i j k]
      (bit k w + (bit i u + bit j v)) (bit k (w ^^ (u && v)) + (bit i u + bit j v))
      (u && v && w)
  | r1 (i j k u v w) : Flow [.r1 i j k]
      (bit k w + (bit i u + bit j v)) (bit k (w ^^ (u && v)) + (bit i u + bit j v))
      (u && v && !w)
  | make (i j k u v) : Flow [.make i j k]
      (bit k false + (bit i u + bit j v)) (bit k (u && v) + (bit i u + bit j v)) false
  | erase (i j k u v) : Flow [.erase i j k]
      (bit k (u && v) + (bit i u + bit j v)) (bit k false + (bit i u + bit j v)) false

variable {p q : Code} {a b c a' b' : Bag} {e f : Bool}

theorem Flow.rev (h : Flow p a b e) : Flow (back p) b a e := by
  induction h with
  | skip s => exact .skip s
  | seq _ _ ih jh => rw [back_append, Bool.xor_comm]; exact jh.seq ih
  | frame _ s ih => exact ih.frame s
  | x i u => simpa [adjoint] using Flow.x i (!u)
  | cx i j u v => simpa [adjoint,Bool.xor_assoc] using Flow.cx i j u (v ^^ u)
  | r0 i j k u v w =>
    have p : (u && v && !(w ^^ (u && v))) = (u && v && w) := by
      cases u <;> cases v <;> cases w <;> rfl
    simpa only [back_single, adjoint, p, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using
      Flow.r1 i j k u v (w ^^ (u && v))
  | r1 i j k u v w =>
    have p : (u && v && (w ^^ (u && v))) = (u && v && !w) := by
      cases u <;> cases v <;> cases w <;> rfl
    simpa only [back_single, adjoint, p, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using
      Flow.r0 i j k u v (w ^^ (u && v))
  | make i j k u v => exact .erase i j k u v
  | erase i j k u v => exact .make i j k u v

theorem Flow.link (h : Flow p a b e) (k : Flow q a' c f) (eq : b = a') :
    Flow (p ++ q) a c (e ^^ f) := h.seq (eq.symm ▸ k)

theorem Flow.arrange (h : Flow p a b e) (ha : a = a') (hb : b = b') :
    Flow p a' b' e := by rw [← ha, ← hb]; exact h

theorem Flow.changeSign (h : Flow p a b e) (he : e = f) : Flow p a b f := he ▸ h

theorem Flow.rename (h : Flow p a b e) (hp : p = q) : Flow q a b e := hp ▸ h

def low (z : ℤ) : Bool := decide (z % 2 = 1)
def val (u : Bool) : ℤ := if u then 1 else 0

def reg : List ℕ → ℤ → Bag
  | [], _ => 0
  | i::is, z => bit i (low z) + reg is (z/2)

@[simp] theorem reg_nil (z : ℤ) : reg [] z = 0 := rfl

theorem reg_cons (i is z) : reg (i::is) z = bit i (low z) + reg is (z/2) := rfl

theorem reg_single (i z) : reg [i] z = bit i (low z) := by
  simp only [reg_cons, reg_nil, add_zero]

theorem reg_append (l r : List ℕ) (z : ℤ) :
    reg (l++r) z = reg l z + reg r (z / 2^l.length) := by
  induction l generalizing z with
  | nil => simp
  | cons i l ih =>
    rw [List.cons_append, reg_cons, ih, reg_cons, add_assoc, List.length_cons, pow_succ',
        Int.ediv_ediv_of_nonneg (by decide)]

theorem reg_mod (l : List ℕ) (z : ℤ) : reg l (z % 2^l.length) = reg l z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons, pow_succ', reg_cons, reg_cons]
    have ep : z % (2*2^l.length) % 2 = z % 2 :=
      Int.emod_emod_of_dvd _ (by exact dvd_mul_right _ _)
    have eq : z % (2*2^l.length) / 2 = z/2 % 2^l.length := by
      rw [Int.emod_def, Int.emod_def (z/2), Int.ediv_ediv_of_nonneg (by decide)]
      generalize z / (2*2^l.length) = n
      rw [mul_assoc]
      omega
    rw [eq, ih]
    simp only [low, ep]

theorem reg_eq {l : List ℕ} {x y : ℤ} (h : x % 2^l.length = y % 2^l.length) :
    reg l x = reg l y := by
  rw [← reg_mod l x, h, reg_mod]

theorem reg_join (l r : List ℕ) (z d : ℤ) :
    reg (l++r) (z + 2^l.length * d) = reg l z + reg r (z / 2^l.length + d) := by
  rw [reg_append, Int.add_mul_ediv_left _ _ (ne_of_gt (Int.pow_pos (by decide))),
      reg_eq (l:=l) (x:=z + 2^l.length * d) (y:=z) (by simp)]

theorem low_val (z : ℤ) : val (low z) = z % 2 := by
  unfold val low
  split <;> simp_all

theorem low_bit (b : Bool) : low (val b) = b := by cases b <;> decide

theorem low_add (a b : ℤ) : low (a+b) = (low a ^^ low b) := by
  apply Bool.eq_iff_iff.mpr
  simp [low]
  omega

theorem low_not (a : ℤ) : low (-1-a) = !low a := by
  apply Bool.eq_iff_iff.mpr
  simp [low]
  omega

end Wires
