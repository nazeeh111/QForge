import ParityCodes

/-! Every accepted replacement preserves both T polarities. Lengths
and conditional counts refer to the actual instruction lists. -/
namespace Parity
set_option maxHeartbeats 2500000

def plusT : Gate → Bool
  | .t _ => true
  | _ => false

def minusT : Gate → Bool
  | .tdg _ => true
  | _ => false

theorem visits (s : Store Bool) (gs : List Gate) :
    (gs.foldl (step scalars) s).pos.length = s.pos.length + gs.countP plusT ∧
    (gs.foldl (step scalars) s).neg.length = s.neg.length + gs.countP minusT := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons]
    have e := ih (step scalars s g)
    rw [e.1,e.2]
    cases g <;> simp [step,List.countP_cons,plusT,minusT] <;> omega

theorem charges (gs : List Gate) (x : Point) :
    (simulation x gs).pos.length = gs.countP plusT ∧
    (simulation x gs).neg.length = gs.countP minusT := by
  simpa [simulation,start] using visits (start scalars x) gs

theorem phase_counts {f g : List Gate} (h : check f g = true) :
    f.reverse.countP plusT = g.reverse.countP plusT ∧
    f.reverse.countP minusT = g.reverse.countP minusT := by
  have e := equivalent h empty
  have hf := charges f empty
  have hg := charges g empty
  rw [List.countP_reverse,List.countP_reverse,List.countP_reverse,List.countP_reverse,
      ← hf.1,← hf.2,← hg.1,← hg.2]
  exact ⟨e.pos.length_eq,e.neg.length_eq⟩

theorem read_size (n m : Nat) : (readBack n m).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [readBack,List.length_cons,ih]

def count (side : Item → List Gate) (guarded : Bool) (xs : List Item) : Nat :=
  (xs.map fun i => if guarded && !i.controlled then 0 else (side i).reverse.length).sum

def sizes (side : Item → Nat) (guarded : Bool) (xs : List Item) : Nat :=
  (xs.map fun i => if guarded && !i.controlled then 0 else side i).sum

theorem left_count (guarded : Bool) (xs : List Item) :
    count Item.left guarded xs = sizes Item.sizeA guarded xs := by
  simp only [count,sizes,Item.left,List.length_reverse,read_size]

theorem right_count (guarded : Bool) (xs : List Item) :
    count Item.right guarded xs = sizes Item.sizeB guarded xs := by
  simp only [count,sizes,Item.right,List.length_reverse,read_size]

#print axioms phase_counts
end Parity
