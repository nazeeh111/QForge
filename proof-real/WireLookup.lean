import WireLeaf

/-! A pruned MSB-first unary-iteration tree. Its address is stored
little endian. No selector can still be live when the circuit returns. -/
namespace Wires
open QForge

def flat (n : ℕ) (f : ℤ → ℤ) : Bool :=
  (List.range (2^n)).all fun j => f j == f 0

def rightHalf (n : ℕ) (f : ℤ → ℤ) (j : ℤ) : ℤ := f (j+2^n)

def visit : List ℕ → List ℕ → List ℕ → Option ℕ → (ℤ → ℤ) → Code
  | [], ys, _, c, f => leaf c ys (f 0)
  | i::is, ys, ts, c, f =>
    if flat (is.length+1) f then leaf c ys (f 0) else
    match c, ts with
    | none, _ =>
      [.x i] ++ visit is ys ts (some i) f ++ [.x i] ++
        visit is ys ts (some i) (rightHalf is.length f)
    | some p, t::rest =>
      leftControl p i t ++ visit is ys rest (some t) f ++ [.cx p t] ++
        visit is ys rest (some t) (rightHalf is.length f) ++ [.erase p i t]
    | some _, [] => []

theorem flat_ok (n : ℕ) (f : ℤ → ℤ) (x : ℤ) (hx : 0 ≤ x ∧ x < 2^n)
    (h : flat n f = true) : f x = f 0 := by
  have ii : x.toNat < 2^n := by
    have hz : (x.toNat:ℤ) < 2^n := by rw [Int.toNat_of_nonneg hx.1]; exact hx.2
    exact_mod_cast hz
  have e := List.all_eq_true.mp h x.toNat (List.mem_range.mpr ii)
  simpa [Int.toNat_of_nonneg hx.1] using e

theorem address_split (i : ℕ) (is : List ℕ) (x : ℤ)
    (hx : 0 ≤ x ∧ x < 2^(is.length+1)) :
    ∃ (b : Bool) (j : ℤ), (0 ≤ j ∧ j < 2^is.length) ∧
      x = (if b then j+2^is.length else j) ∧
      reg (i::is).reverse x = reg is.reverse j + bit i b := by
  rw [pow_succ'] at hx
  let k : ℤ := 2^is.length
  change 0 ≤ x ∧ x < 2*k at hx
  have h (b : Bool) (j : ℤ) (hj : 0 ≤ j ∧ j < k) (eq : x = j + k*val b) :
      reg (i::is).reverse x = reg is.reverse j + bit i b := by
    have ek : k = (2:ℤ)^is.reverse.length := by simp [k]
    rw [eq, List.reverse_cons, ek, reg_join, ← ek, Int.ediv_eq_zero_of_lt hj.1 hj.2,
      zero_add, reg_single, low_bit]
  by_cases e : x<k
  · exact ⟨false,x,⟨hx.1,e⟩,rfl,h false x ⟨hx.1,e⟩ (by simp [val])⟩
  · exact ⟨true,x-k,by change 0 ≤ x-k ∧ x-k < k; omega, by simp [k],
      h true (x-k) (by omega) (by simp [val])⟩

def room (c : Option ℕ) : ℕ := if c.isSome then 0 else 1

theorem visit_ok (is ys ts : List ℕ) (c : Option ℕ) (f : ℤ → ℤ) (u g : Bool) (x old : ℤ)
    (hx : 0 ≤ x ∧ x < 2^is.length) (hs : is.length ≤ ts.length + room c) :
    Flow (visit is ys ts c f)
      (reg ys (slot (enable c u) g (f x) old) + own c u + (reg is.reverse x + reg ts 0))
      (reg ys (slot (enable c u) (!g) (f x) old) + own c u + (reg is.reverse x + reg ts 0)) false := by
  induction is generalizing ts c f u x old with
  | nil =>
    obtain rfl : x = 0 := by simp only [List.length_nil,pow_zero] at hx; omega
    exact (leaf_ok c ys u g (f 0) old).frame _
  | cons i is ih =>
    rw [visit.eq_def]
    dsimp only
    split
    · rename_i h
      rw [flat_ok _ _ x hx h]
      exact (leaf_ok c ys u g (f 0) old).frame _
    · obtain ⟨b,j,hj,hx',hr⟩ := address_split i is x hx
      have eq : f x = if b then rightHalf is.length f j else f j := by
        rw [hx']; cases b <;> rfl
      rw [hr, eq]
      let v := if b then rightHalf is.length f j else f j
      have ep := slot_pair (enable c u) b g (f j) (rightHalf is.length f j) old
      dsimp only at ep
      cases c with
      | none =>
        have ht : is.length ≤ ts.length + room (some i) := by
          simp only [List.length_cons, room, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs
          change is.length ≤ ts.length + 0
          omega
        have l := ih ts (some i) f (true && !b) j (slot true g v old) hj ht
        have r := ih ts (some i) (rightHalf is.length f) (true && b) j
          (slot true (!g) v old) hj ht
        simp only [own,enable,Bool.true_and, v] at l r ep ⊢
        rw [ep.1, ep.2.1] at l
        rw [ep.2.2] at r
        simp only [add_zero]
        exact (under_root i b l r).arrange (by ac_rfl) (by ac_rfl)
      | some p =>
        cases ts with
        | nil => simp [room] at hs
        | cons t ts =>
          have ht : is.length ≤ ts.length + room (some t) := by simpa [room] using hs
          have l := ih ts (some t) f (u && !b) j (slot u g v old) hj ht
          have r := ih ts (some t) (rightHalf is.length f) (u && b) j
            (slot u (!g) v old) hj ht
          simp only [own,enable,v] at l r ep ⊢
          rw [ep.1, ep.2.1] at l
          rw [ep.2.2] at r
          rw [reg_cons t, show low 0 = false by decide, show (0:ℤ)/2 = 0 by decide]
          exact (under_parent p i t u b l r).arrange (by ac_rfl) (by ac_rfl)

#print axioms visit_ok
end Wires
