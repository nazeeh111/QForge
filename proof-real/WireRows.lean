import WireLayout
import WireShape

/-! Exact cost of the zero-padded 2,048-word magnitude lookup. The
statement follows from the actual table definition, including pruning. -/
namespace WideAtan
open Wires CheckedAtan AtanChord
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

def item (j : ℕ) (r : Row) : ℤ :=
  (intercept j r % 68719476736) / 2048 + 33554432 * slope j r

def items : List Row → ℕ → List ℤ
  | [], _ => []
  | x::xs, j => item j x :: items xs (j+1)

theorem item_count (rs : List Row) (j : ℕ) : (items rs j).length = rs.length := by
  induction rs generalizing j with
  | nil => rfl
  | cons x xs ih => simp [items,ih]

theorem item_at (rs : List Row) (j i : ℕ) (h : i < (items rs j).length) :
    (items rs j)[i] = item (j+i) (rs.getD i (0,0)) := by
  induction rs generalizing j i with
  | nil => simp [items] at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : i < (items xs (j+1)).length := by simpa [items] using h
      exact (ih (j+1) i hi).trans (by rw [show j+1+i=j+i.succ by omega]; rfl)

def entries : List ℤ := items coefficients 0 ++ List.replicate 1023 0

theorem entry_cover : Pairs entries valueAt 11 := by
  have hl : (items coefficients 0).length = 1025 := by
    rw [item_count]
    decide +kernel
  constructor
  · unfold entries
    rw [List.length_append,hl,List.length_replicate]
    decide
  · intro j hj
    unfold entries at hj ⊢
    by_cases h : j < 1025
    · have hi : j < (items coefficients 0).length := by omega
      rw [List.getElem_append_left hi,item_at coefficients 0 j hi,Nat.zero_add,
        valueAt,if_pos (by omega)]
      simp only [Int.toNat_natCast]
      rfl
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        valueAt, if_neg (by omega)]

theorem internal_rows : branches 11 entries = 1032 := by
  set_option maxHeartbeats 0 in decide +kernel

theorem table_cost : price table = (4124,1031) := by
  rw [table,price_visit _ _ _ _ _ (by decide),show addr.reverse.length = 11 by decide,
    entry_cover.count,internal_rows]
  rfl

#print axioms table_cost
end WideAtan
