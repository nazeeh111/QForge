import WireFold

/-! A selected table row. When the current subtree is inactive the target
can already contain arbitrary data from the other subtree. The same gate
order is therefore valid on the second traversal after arithmetic. -/
namespace Wires
open QForge

def slot (on loaded : Bool) (v old : ℤ) : ℤ :=
  if on then (if loaded then v else 0) else old

def leaf (ctrl : Option ℕ) : List ℕ → ℤ → Code
  | [], _ => []
  | t::ts, v =>
    (if low v then [toggle ctrl t] else []) ++ leaf ctrl ts (v/2)

theorem slot_div (on g : Bool) (v old : ℤ) :
    slot on g v old / 2 = slot on g (v/2) (old/2) := by
  cases on <;> cases g <;> simp [slot]

theorem leaf_bit (ctrl : Option ℕ) (t : ℕ) (u g : Bool) (v old : ℤ) :
    Flow (if low v then [toggle ctrl t] else [])
      (bit t (low (slot (enable ctrl u) g v old)) + own ctrl u)
      (bit t (low (slot (enable ctrl u) (!g) v old)) + own ctrl u) false := by
  split
  · rename_i hv
    have eq : (low (slot (enable ctrl u) g v old) ^^ enable ctrl u) =
        low (slot (enable ctrl u) (!g) v old) := by
      cases enable ctrl u <;> cases g <;> simp [slot, hv, show low 0 = false by decide]
    rw [← eq]
    exact toggle_ok _ _ _ _
  · rename_i hv
    have eq : low (slot (enable ctrl u) g v old) =
        low (slot (enable ctrl u) (!g) v old) := by
      cases enable ctrl u <;> cases g <;> simp [slot, Bool.eq_false_iff.mpr hv, show low 0 = false by decide]
    rw [eq]
    exact .skip _

theorem leaf_ok (ctrl : Option ℕ) (ts : List ℕ) (u g : Bool) (v old : ℤ) :
    Flow (leaf ctrl ts v)
      (reg ts (slot (enable ctrl u) g v old) + own ctrl u)
      (reg ts (slot (enable ctrl u) (!g) v old) + own ctrl u) false := by
  induction ts generalizing v old with
  | nil => exact .skip _
  | cons t ts ih =>
    have f := (leaf_bit ctrl t u g v old).frame
      (reg ts (slot (enable ctrl u) g (v/2) (old/2)))
    have r := (ih (v/2) (old/2)).frame (bit t (low (slot (enable ctrl u) (!g) v old)))
    rw [reg_cons, reg_cons, slot_div, slot_div]
    exact (f.link r (by ac_rfl)).arrange (by ac_rfl) (by ac_rfl)

theorem slot_pair (on b g : Bool) (l r old : ℤ) :
    let v := if b then r else l
    let fromRow := slot on g v old
    let toRow := slot on (!g) v old
    slot (on && !b) g l fromRow = fromRow ∧
    slot (on && !b) (!g) l fromRow = slot (on && b) g r toRow ∧
    slot (on && b) (!g) r toRow = toRow := by
  cases on <;> cases b <;> cases g <;> exact ⟨rfl,rfl,rfl⟩

def leftControl (c i t : ℕ) : Code := [.x i, .make c i t, .x i]

theorem left_ok (c i t : ℕ) (u b : Bool) :
    Flow (leftControl c i t) (bit c u + bit i b + bit t false)
      (bit c u + bit i b + bit t (u && !b)) false := by
  have l := (Flow.x i b).frame (bit t false + bit c u)
  have r := (Flow.x i (!b)).frame (bit t (u && !b) + bit c u)
  rw [Bool.not_not] at r
  exact ((l.link (Flow.make c i t u (!b)) (by ac_rfl)).link r (by ac_rfl)).arrange
    (by ac_rfl) (by ac_rfl)

theorem under_root {l r : Code} {a m d rest : Bag} (i : ℕ) (b : Bool)
    (left : Flow l (a + bit i (!b) + rest) (m + bit i (!b) + rest) false)
    (right : Flow r (m + bit i b + rest) (d + bit i b + rest) false) :
    Flow ([.x i] ++ l ++ [.x i] ++ r)
      (a + bit i b + rest) (d + bit i b + rest) false := by
  have p := (Flow.x i b).frame (a + rest)
  have q := (Flow.x i (!b)).frame (m + rest)
  rw [Bool.not_not] at q
  exact (((p.link left (by ac_rfl)).link q (by ac_rfl)).link right (by ac_rfl)).arrange (by ac_rfl) rfl

theorem under_parent {l r : Code} {a m d rest : Bag} (c i t : ℕ) (u b : Bool)
    (left : Flow l (a + bit t (u && !b) + rest) (m + bit t (u && !b) + rest) false)
    (right : Flow r (m + bit t (u && b) + rest) (d + bit t (u && b) + rest) false) :
    Flow (leftControl c i t ++ l ++ [.cx c t] ++ r ++ [.erase c i t])
      (a + bit c u + bit i b + bit t false + rest)
      (d + bit c u + bit i b + bit t false + rest) false := by
  have p := (left_ok c i t u b).frame (a + rest)
  have q := (Flow.cx c t u (u && !b)).frame (m + bit i b + rest)
  rw [show ((u && !b) ^^ u) = (u && b) by cases u <;> cases b <;> rfl] at q
  have k := (Flow.erase c i t u b).frame (d + rest)
  have z := (p.link (left.frame (bit c u + bit i b)) (by ac_rfl)).link q (by ac_rfl)
  exact ((z.link (right.frame (bit c u + bit i b)) (by ac_rfl)).link k (by ac_rfl)).arrange
    (by ac_rfl) (by ac_rfl)

#print axioms leaf_ok
end Wires
