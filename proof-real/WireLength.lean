import WireResources

/-!
Count macro and primitive lengths together without materializing the
expanded list in the kernel. Flat subtrees charge for the single emitted
word. Nonconstant nodes pay for the two descents and clean erasure.
-/
namespace WideAtan
open QForge Wires
set_option maxHeartbeats 2300000
set_option maxRecDepth 100000

def sizeOfGate : Gate → ℕ
  | .x _ | .cx .. => 1
  | .r0 .. | .r1 .. => 12
  | .ccx .. => 15
  | .make .. => 11
  | .erase .. => 4

def sizes (p : Code) : ℕ × ℕ := (p.length, (p.map sizeOfGate).sum)

theorem sizes_add (p q : Code) : sizes (p ++ q) = sizes p + sizes q := by
  simp [sizes,Prod.mk_add_mk]

def countSizes : Code → ℕ → ℕ → ℕ × ℕ
  | [], a, b => (a,b)
  | g::gs, a, b => countSizes gs (a+1) (b+sizeOfGate g)

theorem sizes_count (p : Code) (a b : ℕ) : countSizes p a b = (a,b) + sizes p := by
  induction p generalizing a b with
  | nil => simp [countSizes,sizes]
  | cons g gs ih =>
    rw [countSizes,ih]
    simp [sizes,Prod.mk_add_mk,add_assoc,add_comm 1]

theorem fast_sizes (p : Code) : sizes p = countSizes p 0 0 := by
  rw [sizes_count]
  change sizes p = (0:ℕ × ℕ) + sizes p
  rw [zero_add]

def ones : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, v => (if low v then 1 else 0) + ones n (v/2)

def diagonal (u : ℕ) : ℕ × ℕ := (u,u)

theorem leaf_size (ys : List ℕ) (c : Option ℕ) (v : ℤ) :
    sizes (leaf c ys v) = diagonal (ones ys.length v) := by
  induction ys generalizing v with
  | nil => rfl
  | cons y ys ih =>
    rw [leaf,sizes_add,ih,List.length_cons,ones]
    split
    · cases c <;> rfl
    · rfl

def treeSizes (w : ℕ) : ℕ → (ℤ → ℤ) → Bool → ℕ × ℕ
  | 0, f, _ => diagonal (ones w (f 0))
  | k+1, f, top =>
    if flat (k+1) f then diagonal (ones w (f 0)) else
      (if top then (2,2) else (5,18)) +
      treeSizes w k f false + treeSizes w k (rightHalf k f) false

theorem visit_size (is ys ts : List ℕ) (c : Option ℕ) (f : ℤ → ℤ)
    (hs : is.length ≤ ts.length + room c) :
    sizes (visit is ys ts c f) = treeSizes ys.length is.length f c.isNone := by
  induction is generalizing ts c f with
  | nil => exact leaf_size _ _ _
  | cons i is ih =>
    rw [visit.eq_def]
    dsimp only
    rw [List.length_cons,treeSizes]
    split
    · exact leaf_size _ _ _
    · cases c with
      | none =>
        have ht : is.length ≤ ts.length + room (some i) := by
          simp [room] at hs ⊢
          omega
        simp only [sizes_add,ih ts (some i) _ ht]
        change (1,1) + _ + (1,1) + _ = (2,2) + _ + _
        rw [show ((2,2) : ℕ × ℕ) = (1,1)+(1,1) by rfl]
        ac_rfl
      | some p =>
        cases ts with
        | nil => simp [room] at hs
        | cons t ts =>
          have ht : is.length ≤ ts.length + room (some t) := by simpa [room] using hs
          simp only [sizes_add,ih ts (some t) _ ht]
          change (3,13) + _ + (1,1) + _ + (1,4) = (5,18) + _ + _
          rw [show ((5,18) : ℕ × ℕ) = (3,13)+(1,1)+(1,4) by rfl]
          ac_rfl

def listSizes (w : ℕ) : ℕ → List ℤ → Bool → ℕ × ℕ
  | 0, vs, _ => diagonal (ones w (vs.getD 0 0))
  | k+1, vs, top =>
    if same vs then diagonal (ones w (vs.getD 0 0)) else
      (if top then (2,2) else (5,18)) +
      listSizes w k (vs.take (2^k)) false + listSizes w k (vs.drop (2^k)) false

theorem size_list {vs : List ℤ} {f : ℤ → ℤ} {n : ℕ} (h : Pairs vs f n) (w : ℕ) (top : Bool) :
    treeSizes w n f top = listSizes w n vs top := by
  induction n generalizing f vs top with
  | zero =>
    have hz : 0 < vs.length := by rw [h.1]; decide
    rw [treeSizes,listSizes,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hz,
      Option.getD_some,h.2 0 hz,Int.natCast_zero]
  | succ k ih =>
    have hz : 0 < vs.length := by rw [h.1]; exact Nat.pow_pos (by decide)
    rw [treeSizes,listSizes,h.flat_eq,ih h.halves.1 false, ih h.halves.2 false,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hz,Option.getD_some,
      h.2 0 hz,Int.natCast_zero]

#print axioms visit_size
end WideAtan
