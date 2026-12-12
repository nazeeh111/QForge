import ParityCodes
import WireBranch

/-! Complex amplitudes on the entire 100-wire register. Scanning from
the output backwards is important. We evaluate the amplitude at every
destination using the pullback by each permutation and the actual complex
multiplier of each diagonal operation. No quotient by global phase is used. -/
namespace Parity
open Branch (spin)
open LocalGates (root)

set_option maxHeartbeats 2500000

abbrev Vector := Point → ℂ

noncomputable def visit (z : ℂ) (b : Bool) : ℂ := if b then z else 1

/-- Ordinary Schrödinger action. Off-diagonal generators are involutions
on distinct wire indices, as required by the assembly checks. -/
noncomputable def operate (ψ : Vector) : Gate → Vector
  | .x i => fun q => ψ (put q i (!q i))
  | .cx i j => fun q => ψ (put q j (q i ^^ q j))
  | .z i => fun q => spin (q i) * ψ q
  | .cz i j => fun q => spin (q i && q j) * ψ q
  | .t i => fun q => visit root (q i) * ψ q
  | .tdg i => fun q => visit (root^7) (q i) * ψ q

noncomputable def gain (s : Store Bool) : ℂ :=
  spin s.sign * (s.pos.map (visit root)).prod * (s.neg.map (visit (root^7))).prod

theorem spin_add (a b : Bool) : spin (a ^^ b) = spin a * spin b := by
  cases a <;> cases b <;> simp [spin]

theorem gain_step (s : Store Bool) (g : Gate) (ψ : Vector) :
    gain (step scalars s g) * ψ (step scalars s g).bit =
      gain s * operate ψ g s.bit := by
  cases g <;> simp [gain,step,scalars,operate,spin_add] <;> ring

theorem gain_fold (s : Store Bool) (gs : List Gate) (ψ : Vector) :
    gain (gs.foldl (step scalars) s) * ψ (gs.foldl (step scalars) s).bit =
      gain s * gs.reverse.foldl operate ψ s.bit := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih,gain_step,List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil]

theorem value_at (gs : List Gate) (ψ : Vector) (x : Point) :
    gs.reverse.foldl operate ψ x =
      gain (simulation x gs) * ψ (simulation x gs).bit := by
  rw [simulation,gain_fold]
  have h : gain (start scalars x) = 1 := by simp [gain,start,scalars,spin]
  rw [h,one_mul]
  rfl

theorem gain_eq {s t : Store Bool} (h : Match s t) : gain s = gain t := by
  unfold gain
  rw [h.sign,(h.pos.map (visit root)).prod_eq,(h.neg.map (visit (root^7))).prod_eq]

theorem exact_action {f g : List Gate} (h : check f g = true) (ψ : Vector) :
    f.reverse.foldl operate ψ = g.reverse.foldl operate ψ := by
  funext x
  have e := equivalent h x
  rw [value_at,value_at,gain_eq e,e.bits]

/-- On a classical zero, the entire conditional block is skipped. -/
noncomputable def applyBody (b : Bool) (rev : List Gate) (m : Bool) (ψ : Vector) : Vector :=
  if b && !m then ψ else rev.reverse.foldl operate ψ

theorem replacement {i : Item} (h : accept i = true) (m : Bool) (ψ : Vector) :
    applyBody i.controlled i.left m ψ = applyBody i.controlled i.right m ψ := by
  unfold applyBody
  rw [exact_action (f := i.left) (g := i.right) h]

/-- The unchanged intervals may include Hadamards, projectors, classical
state updates or arbitrary operations on a reference system. Both versions
use the same intervening maps, indexed by position. C stores arbitrary
classical history. The vector has a slice for every reference label R. -/
abbrev State (R C : Type) := C × Bool × (R → Vector)

noncomputable def interleave (choose : Item → List Gate)
    (context : ℕ → State R C → State R C) (items : List Item) (j : ℕ) (v : State R C) : State R C :=
  match items with
  | [] => context j v
  | i :: tail =>
    let (r,m,ψ) := context j v
    interleave choose context tail (j+1) (r,m,fun y => applyBody i.controlled (choose i) m (ψ y))

theorem composition {items : List Item} (h : items.all accept = true)
    (context : ℕ → State R C → State R C) (j : ℕ) (v : State R C) :
    interleave Item.left context items j v = interleave Item.right context items j v := by
  induction items generalizing j v with
  | nil => rfl
  | cons i items ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    simp only [interleave,replacement h.1,ih h.2]

#print axioms exact_action
#print axioms composition
end Parity
