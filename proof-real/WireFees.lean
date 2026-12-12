import WireRegisters
import Mathlib.Algebra.Group.Prod

/-! Count T or T† gates and measurements in the signed gate language.
A lookup leaf contains only Clifford gates. An internal controlled node
computes one temporary AND and performs one measured erase. -/
namespace WideAtan
open QForge Wires
set_option maxHeartbeats 2000000

def price (p : Code) : ℕ × ℕ :=
  ((p.map Gate.ts).sum,(p.map Gate.measures).sum)

theorem price_join (p q : Code) : price (p++q) = price p + price q := by
  simp [price,Prod.mk_add_mk]

theorem price_leaf (c : Option ℕ) (ys : List ℕ) (v : ℤ) : price (leaf c ys v) = 0 := by
  induction ys generalizing v with
  | nil => rfl
  | cons t ys ih =>
    rw [leaf,price_join,ih,add_zero]
    split
    · cases c <;> rfl
    · rfl

def nodes : ℕ → (ℤ → ℤ) → ℕ
  | 0, _ => 0
  | n+1, f => if flat (n+1) f then 0 else 1 + nodes n f + nodes n (rightHalf n f)

def charge (n : ℕ) : ℕ × ℕ := (4*n,n)
theorem pay_add (x y : ℕ) : charge (x+y) = charge x + charge y := by
  simp [charge,mul_add,Prod.mk_add_mk]

theorem price_visit (is ys ts : List ℕ) (c : Option ℕ) (f : ℤ → ℤ)
    (hs : is.length ≤ ts.length + room c) :
    price (visit is ys ts c f) = charge (nodes is.length f - room c) := by
  induction is generalizing ts c f with
  | nil =>
    rw [visit,price_leaf,List.length_nil,nodes,Nat.zero_sub]
    rfl
  | cons i is ih =>
    rw [visit.eq_def]
    dsimp only
    rw [List.length_cons,nodes]
    split
    · rw [price_leaf,Nat.zero_sub]; rfl
    · cases c with
      | none =>
        have ht : is.length ≤ ts.length + room (some i) := by
          simp [room] at hs ⊢
          omega
        simp only [price_join,ih ts (some i) _ ht, room, Option.isSome_some,
          Option.isSome_none, Bool.false_eq_true, if_false, if_true, Nat.sub_zero]
        rw [show price [Gate.x i] = 0 by rfl,zero_add,add_zero,
          show 1 + nodes is.length f + nodes is.length (rightHalf is.length f) - 1 =
            nodes is.length f + nodes is.length (rightHalf is.length f) by omega,pay_add]
      | some p =>
        cases ts with
        | nil => simp [room] at hs
        | cons t ts =>
          have ht : is.length ≤ ts.length + room (some t) := by simpa [room] using hs
          simp only [price_join,ih ts (some t) _ ht,room,Option.isSome_some,if_true,Nat.sub_zero]
          rw [show price (leftControl p i t) = (4,0) by rfl, show price [Gate.cx p t] = 0 by rfl,
              show price [Gate.erase p i t] = (0,1) by rfl,add_zero,pay_add,pay_add]
          rw [show charge 1 = (4,0)+(0,1) by rfl]
          ac_rfl

#print axioms price_visit
end WideAtan
