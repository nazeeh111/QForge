import QForge.Semantics
import LocalGates

/-!
Complex branch semantics for the gate dictionary. Each gate occurrence
checks all output columns of its actual local expansion or follows the
projected Hadamard, sign correction and reset. A measurement consumes one
entry of the outcome stream, while a unitary consumes none.
-/
namespace Branch
open QForge
open LocalGates (Macro act gates code hden)
set_option maxHeartbeats 1800000
abbrev Bits := ℕ → Bool
def spin (u : Bool) : ℂ := if u then -1 else 1
def pair (u v : Bool) : ℕ := code u + 2*code v
def triple (u v w : Bool) : ℕ := pair u v + 4*code w

/-- A column has exactly the indicated output support and amplitude. -/
def Expanded (m : Macro) (i k : ℕ) (a : ℂ) :=
  ∀ j < 8, (gates m).foldl act (fun l => if i=l then 1 else 0) j =
    if j = k then a else 0

def Spec (m : Macro) (i k : ℕ) (e : Bool) : Prop :=
  i < (if m = .make then 4 else 8) ∧
  LocalGates.output m i = k ∧ LocalGates.negative m i = e

instance (m i k e) : Decidable (Spec m i k e) := by unfold Spec; infer_instance

theorem Spec.exact {m : Macro} {i k : ℕ} {e : Bool} (h : Spec m i k e) :
    Expanded m i k (spin e) := by
  intro j hj
  rw [LocalGates.exact_columns m i j h.1 hj, h.2.1, h.2.2]; rfl

theorem x_rule : ∀ w : Bool, Spec .x (code w) (code (!w)) false := by decide +kernel
theorem cx_rule : ∀ u v : Bool, Spec .cx (pair u v) (pair u (v ^^ u)) false := by decide +kernel
theorem ccx_rule : ∀ u v w : Bool, Spec .ccx (triple u v w)
    (triple u v (w ^^ (u && v))) false := by decide +kernel
theorem r0_rule : ∀ u v w : Bool, Spec .r0 (triple u v w)
    (triple u v (w ^^ (u && v))) (u && v && w) := by decide +kernel
theorem r1_rule : ∀ u v w : Bool, Spec .r1 (triple u v w)
    (triple u v (w ^^ (u && v))) (u && v && !w) := by decide +kernel
theorem make_rule : ∀ u v : Bool, Spec .make (triple u v false)
    (triple u v (u && v)) false := by decide +kernel

def three (m : Macro) (x y t : ℕ) (q q' : Bits) (a : ℂ) :=
  let d := q t ^^ (q x && q y)
  q' = put q t d ∧ Expanded m (triple (q x) (q y) (q t)) (triple (q x) (q y) d) a

/-- An outcome is fixed before the local gate acts. The erasure rule is
the actual branch coefficient before dividing by its probability amplitude. -/
def Column (q q' : Bits) (r : Bool) (a : ℂ) : Gate → Prop
  | .x t => q' = put q t (!(q t)) ∧ Expanded .x (code (q t)) (code (!(q t))) a
  | .cx x t =>
    q' = put q t (q t ^^ q x) ∧ Expanded .cx (pair (q x) (q t)) (pair (q x) (q t ^^ q x)) a
  | .ccx x y t => three .ccx x y t q q' a
  | .r0 x y t => three .r0 x y t q q' a
  | .r1 x y t => three .r1 x y t q q' a
  | .make x y t => q t = false ∧ three .make x y t q q' a
  | .erase x y t =>
    q t = (q x && q y) ∧ q' = put q t (r ^^ r) ∧
    spin (r && (q x && q y)) *
      act (fun j => if j = code (q t) then 1 else 0) (.h 0) (code r) = a

theorem projected (s : State Bool) (g : Gate) (r : Bool)
    (h : (step scalar s g).bad = false) :
    Column s.wire (step scalar s g).wire r
      (spin (s.sign ^^ (step scalar s g).sign) * (1/hden)^g.measures) g := by
  obtain ⟨q,t,b⟩ := s
  cases g with
  | x i =>
    simp only [Column,step,scalar,Gate.measures,pow_zero,mul_one,Bool.xor_self,Bool.xor_true]
    exact ⟨True.intro,(x_rule _).exact⟩
  | cx i j =>
    simp only [Column,step,scalar,Gate.measures,pow_zero,mul_one,Bool.xor_self]
    exact ⟨True.intro,(cx_rule _ _).exact⟩
  | ccx i j k =>
    simp only [Column,step,scalar,Gate.measures,pow_zero,mul_one,Bool.xor_self]
    exact ⟨rfl,(ccx_rule _ _ _).exact⟩
  | r0 i j k =>
    simp only [Column,step,scalar,Gate.measures,pow_zero,mul_one,← Bool.xor_assoc,
      Bool.xor_self,Bool.false_xor]
    exact ⟨rfl,(r0_rule _ _ _).exact⟩
  | r1 i j k =>
    simp only [Column,step,scalar,Gate.measures,pow_zero,mul_one,← Bool.xor_assoc,
      Bool.xor_self,Bool.false_xor,Bool.xor_true]
    exact ⟨rfl,(r1_rule _ _ _).exact⟩
  | make i j k =>
    have e : q k = false := by simpa [step,scalar] using (Bool.or_eq_false_iff.mp h).2
    simp only [Column,three,step,scalar,Gate.measures,pow_zero,mul_one,
      Bool.xor_self,e,Bool.false_xor]
    exact ⟨True.intro,True.intro,(make_rule _ _).exact⟩
  | erase i j k =>
    have e : q k = (q i && q j) := by
      have he : (q k ^^ (q i && q j)) = false := (Bool.or_eq_false_iff.mp h).2
      simpa using he
    simp only [Column,step,scalar,Gate.measures,pow_one,Bool.xor_self,e]
    refine ⟨True.intro,True.intro,?_⟩
    rw [show spin false = 1 from rfl,one_mul]
    exact (LocalGates.erase (q i && q j) r).1

inductive Evolves : List Gate → Bits → Bits → Bits → ℂ → Prop where
  | empty (q r) : Evolves [] q q r 1
  | gate {g gs q t u r a b} : Column q t (r 0) a g →
      Evolves gs t u (fun i => r (i+g.measures)) b →
      Evolves (g::gs) q u r (a*b)

theorem clean_start (gs : List Gate) (s : State Bool)
    (h : (run scalar gs s).bad = false) : s.bad = false := by
  induction gs generalizing s with
  | nil => exact h
  | cons g gs ih =>
    have hh := ih (step scalar s g) h
    cases g <;> simp [step,scalar] at hh <;> simp_all

theorem signs (a b c : Bool) : spin (a ^^ b) * spin (b ^^ c) = spin (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp [spin]

theorem record (gs : List Gate) (s : State Bool) (r : Bits)
    (h : (run scalar gs s).bad = false) :
    Evolves gs s.wire (run scalar gs s).wire r
      (spin (s.sign ^^ (run scalar gs s).sign) * (1/hden)^(gs.map Gate.measures).sum) := by
  induction gs generalizing s r with
  | nil =>
    simp only [run,List.foldl_nil,Bool.xor_self,List.map_nil,List.sum_nil,pow_zero,mul_one]
    exact .empty _ _
  | cons g gs ih =>
    have f := projected s g (r 0) (clean_start gs (step scalar s g) h)
    have k := ih (step scalar s g) (fun i => r (i+g.measures)) h
    have eq := Evolves.gate (r:=r) f k
    rw [mul_mul_mul_comm,signs,← pow_add] at eq
    rw [List.map_cons,List.sum_cons]
    exact eq

#print axioms projected
#print axioms record
end Branch
