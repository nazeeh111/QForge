import ParityAction

/-!
Relate the categories of the pinned upstream gate set to the normalized
assembly. In particular a CZ line is six upstream instructions. Multipliers
are compared exactly, including their constant phases.
-/
namespace Normalize
open Parity (Point Wire Vector visit operate)
open LocalGates (root hden)
open Branch (spin)
set_option maxHeartbeats 2000000

inductive Term where
  | x (i : Wire)
  | cx (i j : Wire) (h : i ≠ j)
  | z (i : Wire)
  | cz (i j : Wire) (h : i ≠ j)
  | h (i : Wire)
  | s (i : Wire)
  | sdg (i : Wire)
  | t (i : Wire)
  | tdg (i : Wire)

def raw : Term → List Term
  | .cz i j h => [.s i,.s j,.cx i j h,.s j,.z j,.cx i j h]
  | .tdg i => [.z i,.s i,.t i]
  | .sdg i => [.s i,.z i]
  | op => [op]

noncomputable def act (ψ : Vector) : Term → Vector
  | .x i => operate ψ (.x i)
  | .cx i j _ => operate ψ (.cx i j)
  | .z i => operate ψ (.z i)
  | .cz i j _ => operate ψ (.cz i j)
  | .t i => operate ψ (.t i)
  | .tdg i => operate ψ (.tdg i)
  | .s i => fun q => visit (root^2) (q i) * ψ q
  | .sdg i => fun q => visit (root^6) (q i) * ψ q
  | .h i => fun q =>
    let y := Parity.put q i (!q i)
    if q i then (ψ y - ψ q) / hden else (ψ q + ψ y) / hden

def cnot (q : Point) (i j : Wire) := Parity.put q j (q i ^^ q j)

theorem twice (q : Point) (i j : Wire) (h : i ≠ j) : cnot (cnot q i j) i j = q := by
  funext k
  by_cases he : k = j
  · subst k
    simp [cnot,Parity.put,h]
  · simp [cnot,Parity.put,he]

theorem relative (u v : Bool) (a : ℂ) :
    spin (u ^^ v) * (visit (root^2) (u ^^ v) *
      (visit (root^2) v * (visit (root^2) u * a))) = spin (u && v) * a := by
  cases u <;> cases v <;>
    simp [visit,spin,LocalGates.phases.1,← mul_assoc,Complex.I_mul_I]

theorem raw_exact (op : Term) (ψ : Vector) : (raw op).foldl act ψ = act ψ op := by
  cases op with
  | cz i j h =>
    funext q
    change spin (cnot q i j j) * (visit (root^2) (cnot q i j j) *
      (visit (root^2) (cnot (cnot q i j) i j j) *
        (visit (root^2) (cnot (cnot q i j) i j i) * ψ (cnot (cnot q i j) i j)))) = _
    rw [twice q i j h,show cnot q i j j = (q i ^^ q j) by simp [cnot,Parity.put]]
    exact relative _ _ _
  | sdg i =>
    funext q
    change spin (q i) * (visit (root^2) (q i) * ψ q) = visit (root^6) (q i) * ψ q
    cases q i <;> simp [spin,visit,LocalGates.phases.1,LocalGates.phases.2.1]
  | tdg i =>
    funext q
    change visit root (q i) * (visit (root^2) (q i) * (spin (q i) * ψ q)) =
      visit (root^7) (q i) * ψ q
    cases q i
    · simp [visit,spin]
    · rw [show root^7 = root^6 * root by rw [← pow_succ]]
      simp [visit,spin,LocalGates.phases.1,LocalGates.phases.2.1]
      ring
  | _ => rfl

inductive Command where
  | gate (guarded : Bool) (g : Term)
  | measure (i : Wire)

def expand : Command → List Command
  | .gate b g => (raw g).map (.gate b)
  | .measure i => [.measure i]

structure State (R : Type) where
  outcomes : ℕ → Bool
  current : Bool
  amplitude : R → Vector

noncomputable def applyCommand (s : State R) : Command → State R
  | .gate b g =>
      if b && !s.current then s else {s with amplitude := fun y => act (s.amplitude y) g}
  | .measure i => ⟨fun j => s.outcomes (j+1),s.outcomes 0, fun y q =>
      if q i = s.outcomes 0 then s.amplitude y q else 0⟩

theorem gate_list (b m : Bool) (r : ℕ → Bool) (ψ : R → Vector) (gs : List Term) :
    (gs.map (Command.gate b)).foldl applyCommand (⟨r,m,ψ⟩ : State R) =
      if b && !m then ⟨r,m,ψ⟩ else ⟨r,m,fun y => gs.foldl act (ψ y)⟩ := by
  induction gs generalizing ψ with
  | nil => simp
  | cons g gs ih =>
    by_cases he : (b && !m) = true
    · simpa only [List.map_cons,List.foldl_cons,applyCommand,if_pos he] using ih ψ
    · simpa only [List.map_cons,List.foldl_cons,applyCommand,if_neg he] using
        ih (fun y => act (ψ y) g)

theorem one_exact (s : State R) (cmd : Command) :
    (expand cmd).foldl applyCommand s = applyCommand s cmd := by
  cases s with
  | mk r m ψ =>
    cases cmd with
    | measure i => rfl
    | gate b g => simp only [expand,gate_list,raw_exact,applyCommand]

theorem normalized (s : State R) (program : List Command) :
    (program.flatMap expand).foldl applyCommand s = program.foldl applyCommand s := by
  induction program generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,List.foldl_append,one_exact,ih,List.foldl_cons]

def tCost : Command → ℕ
  | .gate _ (.t _) | .gate _ (.tdg _) => 1
  | _ => 0

def measurements : Command → ℕ
  | .measure _ => 1
  | _ => 0

theorem costs (program : List Command) :
    ((program.flatMap expand).map tCost).sum = (program.map tCost).sum ∧
    ((program.flatMap expand).map measurements).sum = (program.map measurements).sum := by
  have localCost (c : Command) : ((expand c).map tCost).sum = tCost c ∧
      ((expand c).map measurements).sum = measurements c := by
    cases c with
    | measure i => exact ⟨rfl,rfl⟩
    | gate b g => cases g <;> exact ⟨rfl,rfl⟩
  induction program with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,localCost c,
      List.map_cons,List.sum_cons,ih.1,ih.2,and_self]

#print axioms raw_exact
#print axioms normalized
#print axioms costs
end Normalize
