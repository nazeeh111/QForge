import Expand

/-!
Structural properties of the flattened program. The physical wires for
every generated two-qubit gate are distinct and in range. T and inverse T
are counted on the expanded list, as are measurements and classically
conditioned gates. These results hold before serialization.
-/
namespace Physical
open QForge LocalGates
set_option maxHeartbeats 1500000

def valid (n : ℕ) : Instr → Bool
  | .gate (.x t) | .gate (.h t) | .gate (.phase t _) | .measure t | .ifX t => t < n
  | .gate (.cx a t) | .ifCZ a t => a < n && t < n && a != t

def tCost : Instr → ℕ
  | .gate (.phase _ 1) | .gate (.phase _ 7) => 1
  | _ => 0

def measured : Instr → ℕ
  | .measure _ => 1
  | _ => 0

def conditional : Instr → ℕ
  | .ifX _ | .ifCZ _ _ => 1
  | _ => 0

def total (f : Instr → ℕ) (gs : List Instr) := (gs.map f).sum

theorem total_append (f : Instr → ℕ) (l r : List Instr) :
    total f (l ++ r) = total f l + total f r := by
  simp [total]

theorem valid_group (g : Gate) (n : ℕ) (h : Gate.legal n g = true) :
    (expand g).all (valid n) = true := by
  cases g <;> simp [Gate.legal] at h <;>
    simp [expand,unitary,gates,relocate,valid] <;> simp_all

theorem all_valid (gs : List Gate) (n : ℕ) (h : gs.all (Gate.legal n) = true) :
    (primitives gs).all (valid n) = true := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    change (expand g ++ primitives gs).all (valid n) = true
    rw [List.all_append,valid_group g n h.1,ih h.2]
    rfl

theorem charges (gs : List Gate) :
    total tCost (primitives gs) = (gs.map Gate.ts).sum ∧
    total measured (primitives gs) = (gs.map Gate.measures).sum ∧
    total conditional (primitives gs) = 2 * (gs.map Gate.measures).sum := by
  induction gs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons g gs ih =>
    have costs : total tCost (expand g) = g.ts ∧
        total measured (expand g) = g.measures ∧
        total conditional (expand g) = 2 * g.measures := by
      cases g <;> simp [total,expand,unitary,gates,relocate,tCost,measured,conditional,
                         Gate.ts,Gate.measures]
    obtain ⟨t,m,c⟩ := costs
    rw [show primitives (g::gs) = expand g ++ primitives gs from rfl]
    simp [total_append,t,m,c,ih.1,ih.2.1,ih.2.2,mul_add]

#print axioms all_valid
#print axioms charges
end Physical
