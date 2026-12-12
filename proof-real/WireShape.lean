import WireFees

/-!
A faster reduction path for the number of nonconstant table nodes. Split a
list once at each level instead of repeatedly indexing the coefficient list
from the root. The proof connects the two ways of counting.
-/
namespace WideAtan
open Wires
set_option maxHeartbeats 1500000

def same (vs : List ℤ) : Bool := vs.all (fun x => x == vs.getD 0 0)

def branches : ℕ → List ℤ → ℕ
  | 0, _ => 0
  | n+1, vs =>
    if same vs then 0 else
      1 + branches n (vs.take (2^n)) + branches n (vs.drop (2^n))

def Pairs (vs : List ℤ) (f : ℤ → ℤ) (n : ℕ) :=
  vs.length = 2^n ∧ ∀ j : ℕ, ∀ h : j < vs.length, vs[j]'h = f j

variable {vs : List ℤ} {f : ℤ → ℤ} {n : ℕ}

theorem Pairs.flat_eq (h : Pairs vs f n) : flat n f = same vs := by
  have hl := h.1
  have hp : 0 < vs.length := hl.symm ▸ Nat.pow_pos (by decide : 0 < 2)
  have he : vs.getD 0 0 = f 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
        Option.getD_some, h.2 0 hp, Int.natCast_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [flat,same,he,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro hf x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [h.2 j hj]
    exact hf j (by omega)
  · intro hv j hj
    have hh : j < vs.length := by omega
    rw [← h.2 j hh]
    exact hv _ (List.getElem_mem hh)

theorem Pairs.halves (h : Pairs vs f (n+1)) :
    Pairs (vs.take (2^n)) f n ∧ Pairs (vs.drop (2^n)) (rightHalf n f) n := by
  have hl := h.1
  rw [pow_succ] at hl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [List.length_take]; omega
  · intro j hj
    rw [List.getElem_take]
    apply h.2
  · rw [List.length_drop]; omega
  · intro j hj
    have hh : 2^n+j < vs.length := by rw [List.length_drop] at hj; omega
    rw [List.getElem_drop, h.2 _ hh]
    simp [rightHalf,add_comm]

theorem Pairs.count (h : Pairs vs f n) : nodes n f = branches n vs := by
  induction n generalizing f vs with
  | zero => rfl
  | succ n ih =>
    rw [nodes,branches,h.flat_eq,ih h.halves.1,ih h.halves.2]

#print axioms Pairs.count
end WideAtan
