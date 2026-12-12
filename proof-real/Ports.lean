import Primitive

/-!
Relabel a three-wire operator on distinct physical wires. The local
matrix is recovered by fixing the remaining coordinates, with no
assumption on their values or on the complex amplitudes.
-/
namespace Physical
open QForge Branch LocalGates
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

structure Ports where
  a : ℕ
  b : ℕ
  t : ℕ
  ab : a ≠ b
  atne : a ≠ t
  bt : b ≠ t

namespace Ports
variable (p : Ports)

def port (i : ℕ) := if i = 0 then p.a else if i = 1 then p.b else p.t
def read (q : Bits) := triple (q p.a) (q p.b) (q p.t)

def write (q : Bits) (j : ℕ) : Bits :=
  fun i => if i=p.a then j.testBit 0 else if i=p.b then j.testBit 1 else
    if i=p.t then j.testBit 2 else q i

def rename : Op → Op
  | .x t => .x (p.port t)
  | .cx c t => .cx (p.port c) (p.port t)
  | .phase t k => .phase (p.port t) k
  | .h t => .h (p.port t)

theorem encode : ∀ (u v w : Bool), triple u v w < 8 ∧
    (triple u v w).testBit 0 = u ∧ (triple u v w).testBit 1 = v ∧
    (triple u v w).testBit 2 = w := by decide +kernel

theorem decode : ∀ j : Fin 8, triple (j.val.testBit 0) (j.val.testBit 1) (j.val.testBit 2) =
    j.val := by decide +kernel

theorem read_lt (q : Bits) : p.read q < 8 := (encode _ _ _).1

@[simp] theorem write_a (q : Bits) (j : ℕ) : p.write q j p.a = j.testBit 0 := by
  simp [write]
@[simp] theorem write_b (q : Bits) (j : ℕ) : p.write q j p.b = j.testBit 1 := by
  simp [write,Ne.symm p.ab]
@[simp] theorem write_t (q : Bits) (j : ℕ) : p.write q j p.t = j.testBit 2 := by
  simp [write,Ne.symm p.atne,Ne.symm p.bt]

theorem write_port (q : Bits) (j k : ℕ) (hk : k < 3) :
    p.write q j (p.port k) = j.testBit k := by
  have h : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases h with rfl | rfl | rfl <;> simp [port]

theorem read_write (q : Bits) (j : ℕ) (hj : j < 8) : p.read (p.write q j) = j := by
  simp only [read,write_a,write_b,write_t]
  exact decode ⟨j,hj⟩

theorem write_read (q : Bits) : p.write q (p.read q) = q := by
  obtain ⟨_,ha,hb,ht⟩ := encode (q p.a) (q p.b) (q p.t)
  funext i
  by_cases h : i=p.a
  · subst i; rw [write_a]; exact ha
  by_cases g : i=p.b
  · subst i; rw [write_b]; exact hb
  by_cases u : i=p.t
  · subst i; rw [write_t]; exact ht
  simp [write,h,g,u]

@[simp] theorem write_again (q : Bits) (i j : ℕ) :
    p.write (p.write q i) j = p.write q j := by
  funext l
  simp only [write]
  split_ifs <;> rfl

theorem flip_bit (i k j : ℕ) :
    (LocalGates.flip i k).testBit j = (i.testBit j ^^ decide (k=j)) := by
  rw [LocalGates.flip,Nat.testBit_xor,Nat.testBit_two_pow]

theorem write_flip (q : Bits) (i k : ℕ) (hk : k < 3) :
    toggle (p.write q i) (p.port k) = p.write q (flip i k) := by
  funext j
  have h : k=0 ∨ k=1 ∨ k=2 := by omega
  by_cases ha : j=p.a
  · subst j
    rw [write_a,flip_bit]
    rcases h with rfl | rfl | rfl <;>
      simp [toggle,put,port,p.ab,p.atne]
  by_cases hb : j=p.b
  · subst j
    rcases h with rfl | rfl | rfl <;>
      simp [toggle,put,port,Ne.symm p.ab,p.bt,flip_bit]
  by_cases ht : j=p.t
  · subst j
    rcases h with rfl | rfl | rfl <;>
      simp [toggle,put,port,Ne.symm p.atne,Ne.symm p.bt,flip_bit]
  rcases h with rfl | rfl | rfl <;> simp [toggle,put,port,write,ha,hb,ht]

theorem write_control (q : Bits) (i c t : ℕ) (hc : c < 3) (ht : t < 3) :
    controlled (p.write q i) (p.port c) (p.port t) =
      if i.testBit c then p.write q (flip i t) else p.write q i := by
  rw [← p.write_flip q i t ht, controlled,p.write_port q i c hc]
  cases i.testBit c <;> simp [toggle]

theorem flip_lt (i t : ℕ) (hi : i < 8) (ht : t < 3) : flip i t < 8 := by
  have h : 2^t < 2^3 := Nat.pow_lt_pow_right (by decide) ht
  exact Nat.xor_lt_two_pow (n:=3) hi h

def fits : Op → Bool
  | .x t | .h t | .phase t _ => decide (t < 3)
  | .cx c t => decide (c < 3 ∧ t < 3)

theorem gates_fit (m : Macro) : (gates m).all fits = true := by
  cases m <;> decide +kernel

def Slice (q : Bits) (z : ℂ) (ψ : Wave) (v : ℕ → ℂ) :=
  ∀ j < 8, ψ (p.write q j) = z * v j

theorem apply_slice {q : Bits} {z : ℂ} {ψ : Wave} {v : ℕ → ℂ} (g : Op)
    (hg : fits g = true) (h : p.Slice q z ψ v) :
    p.Slice q z (applyOp ψ (p.rename g)) (act v g) := by
  intro i hi
  cases g with
  | x t =>
    have ht : t < 3 := of_decide_eq_true hg
    simp only [rename,applyOp]
    rw [p.write_flip q i t ht,h _ (flip_lt i t hi ht)]
    rfl
  | cx c t =>
    obtain ⟨hc,ht⟩ : c < 3 ∧ t < 3 := of_decide_eq_true hg
    simp only [rename,applyOp]
    rw [p.write_control q i c t hc ht,act]
    cases i.testBit c <;> simp [h i hi,h _ (flip_lt i t hi ht)]
  | phase t k =>
    have ht : t < 3 := of_decide_eq_true hg
    simp only [rename,applyOp]
    rw [p.write_port q i t ht,act,h i hi]
    cases i.testBit t <;> simp [mul_left_comm]
  | h t =>
    have ht : t < 3 := of_decide_eq_true hg
    simp only [rename,applyOp]
    rw [p.write_port q i t ht,p.write_flip q i t ht,act,h i hi,h _ (flip_lt i t hi ht)]
    cases i.testBit t <;> simp only [Bool.false_eq_true,if_false,if_true] <;> ring

theorem fold_slice {q : Bits} {z : ℂ} {ψ : Wave} {v : ℕ → ℂ} (gs : List Op)
    (hg : gs.all fits = true) (h : p.Slice q z ψ v) :
    p.Slice q z ((gs.map p.rename).foldl applyOp ψ) (gs.foldl act v) := by
  induction gs generalizing ψ v with
  | nil => exact h
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hg
    exact ih hg.2 (p.apply_slice g hg.1 h)

#print axioms fold_slice
end Ports
end Physical
