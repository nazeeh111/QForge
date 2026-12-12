import Expand

/-! Linearity is proved for the whole physical program on an arbitrary
fixed measurement record. The branches are unnormalized linear maps. -/
namespace Physical
open Branch LocalGates
set_option maxHeartbeats 1500000

theorem op_add (g : Op) (f v : Wave) :
    applyOp (f+v) g = applyOp f g + applyOp v g := by
  funext y
  cases g with
  | phase t k => cases h : y t <;> simp [applyOp,h,mul_add]
  | h t => cases h : y t <;> simp [applyOp,h] <;> ring
  | x => rfl
  | cx => rfl

theorem execute_add (gs : List Instr) (r : Bits) (m : Bool) (f v : Wave) :
    execute gs r m (f+v) = execute gs r m f + execute gs r m v := by
  induction gs generalizing r m f v with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | gate g => rw [execute,op_add,ih,execute,execute]
    | measure t =>
      have h : project (r 0) t (f+v) = project (r 0) t f + project (r 0) t v := by
        funext y; by_cases e : y t = r 0 <;> simp [project,e]
      simp only [execute,h,ih]
    | ifCZ x y =>
      have h : correct m x y (f+v) = correct m x y f + correct m x y v := by
        funext u; simp [correct,mul_add]
      simp only [execute,h,ih]
    | ifX t =>
      cases m <;> simp [execute,reset,op_add,ih]

theorem execute_zero (gs : List Instr) (r : Bits) (m : Bool) :
    execute gs r m 0 = 0 := by
  have h := execute_add gs r m 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem execute_sum {A : Type} (gs : List Instr) (r : Bits) (m : Bool) (xs : List A)
    (f : A → Wave) :
    execute gs r m (xs.map f).sum = (xs.map fun x => execute gs r m (f x)).sum := by
  induction xs with
  | nil => exact execute_zero gs r m
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,execute_add,ih]

#print axioms execute_sum
end Physical
