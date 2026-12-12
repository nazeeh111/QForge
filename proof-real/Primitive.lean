import WireBranch

/-!
Physical instructions on a numbered register. A vector gives a complex
amplitude for every assignment of wire values. Instructions read only
their designated bits, so this semantics needs no exponential array.
A record fixes successive projective measurement outcomes, in order.
The single classical register retains the most recently measured bit.
-/
namespace Physical
open QForge Branch LocalGates
set_option maxHeartbeats 1500000

abbrev Wave := Bits → ℂ

noncomputable def ket (q : Bits) (z : ℂ) : Wave := by
  classical
  exact fun y => if y = q then z else 0

def toggle (q : Bits) (t : ℕ) : Bits := put q t (!(q t))

def controlled (q : Bits) (x t : ℕ) : Bits := put q t (q t ^^ q x)

@[simp] theorem put_here (q : Bits) (t : ℕ) (b : Bool) : put q t b t = b := by
  simp [put]

@[simp] theorem overwrite (q : Bits) (t : ℕ) (a b : Bool) :
    put (put q t a) t b = put q t b := by
  funext i
  by_cases h : i=t <;> simp [put,h]

@[simp] theorem put_back (q : Bits) (t : ℕ) : put q t (q t) = q := by
  funext i
  by_cases h : i=t <;> simp [put,h]

@[simp] theorem toggle_twice (q : Bits) (t : ℕ) : toggle (toggle q t) t = q := by
  simp [toggle]

theorem cx_twice (q : Bits) (x t : ℕ) (h : x ≠ t) :
    controlled (controlled q x t) x t = q := by
  have hx : controlled q x t x = q x := by simp [controlled,put,h]
  unfold controlled at hx ⊢
  rw [hx,put_here,overwrite,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,put_back]

/-- The physical operation is evaluated on total wire assignments, in
the computational basis. The target for X, CX and H is a real wire label. -/
noncomputable def applyOp (ψ : Wave) (g : Op) : Wave :=
  match g with
  | .x t => fun y => ψ (toggle y t)
  | .cx c t => fun y => ψ (controlled y c t)
  | .phase t n => fun y => if y t then root^n * ψ y else ψ y
  | .h t => fun y => if y t then (ψ (toggle y t) - ψ y) / hden
                      else (ψ y + ψ (toggle y t)) / hden

noncomputable def project (m : Bool) (t : ℕ) (ψ : Wave) : Wave :=
  fun y => if y t = m then ψ y else 0

noncomputable def correct (m : Bool) (x y : ℕ) (ψ : Wave) : Wave :=
  fun q => spin (m && (q x && q y)) * ψ q

noncomputable def reset (m : Bool) (t : ℕ) (ψ : Wave) : Wave :=
  if m then applyOp ψ (.x t) else ψ

inductive Instr where
  | gate (g : Op)
  | measure (t : ℕ)
  | ifCZ (x y : ℕ)
  | ifX (t : ℕ)
deriving DecidableEq

/-- Apply the listed primitive operations, without looking at their origin
or at any decomposition boundaries. Measurement weights are not normalized. -/
noncomputable def execute : List Instr → Bits → Bool → Wave → Wave
  | [], _, _, ψ => ψ
  | .gate g :: gs, r, m, ψ => execute gs r m (applyOp ψ g)
  | .measure t :: gs, r, _, ψ =>
      execute gs (fun i => r (i+1)) (r 0) (project (r 0) t ψ)
  | .ifCZ x y :: gs, r, m, ψ => execute gs r m (correct m x y ψ)
  | .ifX t :: gs, r, m, ψ => execute gs r m (reset m t ψ)

theorem ket_permute (q : Bits) (a : ℂ) (f : Bits → Bits) (h : ∀ u, f (f u) = u) :
    (fun y => ket q a (f y)) = ket (f q) a := by
  classical
  funext y
  have e : f y = q ↔ y = f q :=
    ⟨fun eq => (h y).symm.trans (congrArg f eq), fun eq => (congrArg f eq).trans (h q)⟩
  simp only [ket,e]

theorem ket_x (q : Bits) (a : ℂ) (t : ℕ) :
    applyOp (ket q a) (.x t) = ket (toggle q t) a :=
  ket_permute q a (fun u => toggle u t) (fun u => toggle_twice u t)

theorem ket_cx (q : Bits) (a : ℂ) (x t : ℕ) (h : x ≠ t) :
    applyOp (ket q a) (.cx x t) = ket (controlled q x t) a :=
  ket_permute q a (fun u => controlled u x t) (fun u => cx_twice u x t h)

theorem ket_h_measure (q : Bits) (a : ℂ) (m : Bool) (t : ℕ) :
    project m t (applyOp (ket q a) (.h t)) =
      ket (put q t m) (spin (m && q t) * a / hden) := by
  classical
  funext y
  by_cases e : y = put q t m
  · subst y
    have same (v : Bool) : put q t v = q ↔ v = q t := by
      constructor
      · intro h
        simpa using congrFun h t
      · intro h
        rw [h,put_back]
    simp only [project,applyOp,put_here,if_true,toggle,overwrite,ket,same]
    cases m <;> cases q t <;> simp [spin]
  · by_cases hm : y t = m
    · have h₁ : y ≠ q := by
        intro h
        apply e
        rw [← hm, ← h, put_back]
      have h₂ : toggle y t ≠ q := by
        intro h
        apply e
        rw [← hm,← h,toggle,overwrite,put_back]
      simp [project,applyOp,ket,e,h₁,h₂]
    · simp [project,hm,ket,e]

theorem ket_correct (q : Bits) (a : ℂ) (m : Bool) (x y : ℕ) :
    correct m x y (ket q a) = ket q (spin (m && (q x && q y)) * a) := by
  classical
  funext u
  by_cases h : u=q <;> simp [correct,ket,h]

theorem erase_step (q : Bits) (a : ℂ) (m : Bool) (x y t : ℕ) (hx : x ≠ t) (hy : y ≠ t)
    (ht : q t = (q x && q y)) :
    reset m t (correct m x y (project m t (applyOp (ket q a) (.h t)))) =
      ket (put q t false) (a * (1 / hden)) := by
  rw [ket_h_measure,ket_correct]
  have h₁ : put q t m x = q x := by simp [put,hx]
  have h₂ : put q t m y = q y := by simp [put,hy]
  rw [h₁,h₂,← ht]
  have cancel (b : Bool) : spin b * (spin b * a / hden) = a * (1/hden) := by
    cases b <;> simp [spin,div_eq_mul_inv]
  rw [cancel]
  cases m
  · rfl
  · rw [reset,if_pos rfl,ket_x,toggle,put_here,overwrite]
    rfl

#print axioms erase_step
end Physical
