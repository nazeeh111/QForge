import Ports

/-! Transfer a verified local column to the entire register, including
every destination with a different assignment outside the three ports. -/
namespace Physical.Ports
open QForge Branch LocalGates
set_option maxHeartbeats 2500000
variable (p : Ports)

theorem coordinates (y q : Bits) (j : ℕ) (hj : j < 8) :
    p.write y j = q ↔ p.write y 0 = p.write q 0 ∧ p.read q = j := by
  constructor
  · intro h
    rw [← h,p.write_again,p.read_write y j hj]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩
    have e := congrArg (fun w => p.write w (p.read q)) h
    simpa only [write_again,write_read] using e

theorem initial_slice (q y : Bits) (a : ℂ) :
    p.Slice y (ket (p.write q 0) a (p.write y 0)) (ket q a)
      (fun j => if p.read q = j then 1 else 0) := by
  classical
  intro i hi
  simp only [ket, p.coordinates y q i hi]
  split_ifs <;> simp_all

theorem final_slice (m : Macro) (q q' : Bits) (a gain : ℂ)
    (hr : p.write q' 0 = p.write q 0)
    (h : Expanded m (p.read q) (p.read q') gain) :
    ((gates m).map p.rename).foldl applyOp (ket q a) = ket q' (a * gain) := by
  classical
  funext y
  have step := p.fold_slice (gates m) (gates_fit m) (p.initial_slice q y a)
  have e := step (p.read y) (p.read_lt y)
  rw [p.write_read, h (p.read y) (p.read_lt y)] at e
  rw [e]
  by_cases eq : y=q'
  · subst y; simp [ket,hr]
  · have diff : ¬(p.write y 0 = p.write q 0 ∧ p.read y = p.read q') := by
      rintro ⟨he,hd⟩
      apply eq
      have j := (p.coordinates y q' (p.read y) (p.read_lt y)).mpr
        ⟨he.trans hr.symm,hd.symm⟩
      rwa [p.write_read] at j
    by_cases h₁ : p.write y 0 = p.write q 0
    · have h₂ : p.read y ≠ p.read q' := fun t => diff ⟨h₁,t⟩
      simp [ket,eq,h₂]
    · simp [ket,eq,h₁]

theorem update_read (q : Bits) (v : Bool) :
    p.read (put q p.t v) = triple (q p.a) (q p.b) v := by
  simp [read,put,p.atne,p.bt]

theorem update_frame (q : Bits) (v : Bool) :
    p.write (put q p.t v) 0 = p.write q 0 := by
  funext i
  by_cases e : i=p.t
  · subst i; simp
  · simp only [write,put,if_neg e]

theorem lift_three (m : Macro) (q q' : Bits) (a gain : ℂ)
    (h : three m p.a p.b p.t q q' gain) :
    ((gates m).map p.rename).foldl applyOp (ket q a) = ket q' (a * gain) := by
  obtain ⟨eq,h⟩ := h
  subst q'
  apply p.final_slice m q _ a gain (p.update_frame _ _)
  rw [p.update_read]
  exact h

#print axioms lift_three
end Physical.Ports
