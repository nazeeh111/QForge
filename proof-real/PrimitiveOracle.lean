import PrimitiveStats
import PrimitiveLinear
import WireChannel
import WireResources
import WireSpec

/-! The same expanded program handles every signed input, accumulator
and reference component. The traces below execute every primitive,
including the conditional instructions after each projection. -/
namespace Physical
open QForge Branch
set_option maxHeartbeats 2500000

theorem keep_frame {n : ℕ} {gs : List Gate} (hl : gs.all (Gate.legal n) = true)
    (s : State Bool) (j : ℕ) (hj : n ≤ j) : (run scalar gs s).wire j = s.wire j := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hl
    change (run scalar gs (step scalar s g)).wire j = _
    rw [ih hl.2]
    have le := hl.1
    cases g <;> simp [Gate.legal] at le <;>
      simp only [step,put] <;> split <;> first | rfl | omega

/-- Transport a column without reducing any large concrete program. -/
theorem named_column {n : ℕ} {gs : List Gate} {q u dst r : Bits} {gain c : ℂ}
    (ok : Evolves gs q u r gain) (hl : gs.all (Gate.legal n) = true)
    (hd : u = dst) (hc : gain = c) (m : Bool) (a : ℂ) :
    execute (primitives gs) r m (ket q a) = ket dst (a*c) := by
  rw [column ok hl m a,hd,hc]

theorem weighted_sum {A : Type} (ls : List Instr) (r : Bits) (m : Bool)
    (xs : List A) (c : ℂ) (src dst : A → Bits) (ψ : A → ℂ)
    (h : ∀ x ∈ xs, execute ls r m (ket (src x) (ψ x)) = ket (dst x) (ψ x * c))
    (d : Bits) :
    execute ls r m (xs.map fun p => ket (src p) (ψ p)).sum d =
      c * (xs.map fun p => ket (dst p) (ψ p)).sum d := by
  classical
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,execute_zero,Pi.zero_apply,mul_zero]
  | cons x xs ih =>
    have hx := h x (by simp)
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,execute_add,hx,Pi.add_apply,rest,mul_add]
    by_cases e : d = dst x <;> simp [ket,e,mul_comm]

end Physical

namespace WideAtan
open QForge Physical Branch CheckedAtan AtanChord
open scoped ComplexConjugate
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def program := primitives circuit

theorem primitive_valid : program.all (valid 100) = true :=
  all_valid circuit 100 legal

theorem primitive_charges :
    total tCost program = 16472 ∧ total measured program = 2132 ∧
    total conditional program = 4264 := by
  obtain ⟨t,m,c⟩ := charges circuit
  exact ⟨t.trans resources.1,m.trans resources.2,
    c.trans (congrArg (2 * ·) resources.2)⟩

theorem full_assignment (p : Input) (h : allowed p) : (finalState p).wire = ideal p := by
  funext j
  by_cases hj : j < 100
  · exact (scalar_ok p h).2.2 j hj
  · rw [finalState,keep_frame legal _ _ (Nat.le_of_not_gt hj)]
    have h₁ : ¬ j < 25 := by omega
    have h₂ : ¬ j < 2*25 := by omega
    simp [startState,ideal,basis,word,h₁,h₂]

theorem primitive_on_basis (p : Input) (h : allowed p) (r : Bits) (m : Bool) (a : ℂ) :
    Physical.execute (primitives circuit) r m (ket (startState p).wire a) = ket (ideal p) (a * factor) :=
  @named_column 100 circuit (startState p).wire (finalState p).wire (ideal p) r
    (coefficient p) factor (exact_branch p h r).1 legal
    (full_assignment p h) (coefficient_ok p h) m a

theorem factor_eq : factor = (1/LocalGates.hden)^2132 :=
  congrArg (fun n : ℕ => (1/LocalGates.hden)^n) resources.2

/-- The single z and error bound are independent of the output word,
initial classical bit, and measurement history. -/
theorem primitive_arctangent :
    ∀ x : ℤ, -8388608 ≤ x → x ≤ 8388608 →
    ∃ z : ℤ, (-16777216 ≤ z ∧ z < 16777216) ∧
      |(z:ℝ)/8388608 - Real.arctan ((x:ℝ)/8388608)| ≤ 1/8000000 ∧
      ∀ b : ℕ, b < 33554432 → ∀ r : Bits, ∀ m : Bool, ∀ a : ℂ,
      Physical.execute program r m (ket (word 25 (x%33554432).toNat b) a) =
      ket (word 25 (x%33554432).toNat ((b+(z%33554432).toNat)%33554432))
        (a * (1/LocalGates.hden)^2132) := by
  intro x lo hi
  have hx := And.intro lo hi
  refine ⟨signedCode coefficients x,range_ok x hx,CheckedAtan.signed_grid x hx,?_⟩
  intro b hb r m a
  have h : allowed (x,b) := ⟨hx,hb⟩
  unfold program
  exact @named_column 100 circuit (startState (x,b)).wire (finalState (x,b)).wire
    (ideal (x,b)) r (coefficient (x,b)) ((1/LocalGates.hden)^2132)
    (exact_branch (x,b) h r).1 legal (full_assignment _ h)
    ((coefficient_ok _ h).trans factor_eq) m a

noncomputable def prepare (ψ : Input → R → ℂ) (xs : List Input) (y : R) : Wave :=
  (xs.map fun p => ket (startState p).wire (ψ p y)).sum

noncomputable def target (ψ : Input → R → ℂ) (xs : List Input) (y : R) : Wave :=
  (xs.map fun p => ket (ideal p) (ψ p y)).sum

theorem primitive_superposition (ψ : Input → R → ℂ) (xs : List Input)
    (h : ∀ p ∈ xs, allowed p) (r : Bits) (m : Bool) (d : Bits) (y : R) :
    Physical.execute program r m (prepare ψ xs y) d = factor * target ψ xs y d :=
  weighted_sum (primitives circuit) r m xs factor (fun p => (startState p).wire) ideal
    (fun p => ψ p y) (fun p hp => primitive_on_basis p (h p hp) r m (ψ p y)) d

def extendRecord {n : ℕ} (s : Fin n → Bool) : Bits :=
  fun i => if h : i<n then s ⟨i,h⟩ else false

/-- The partial trace uses the actual record in each summand. -/
theorem primitive_trace (ψ : Input → R → ℂ) (xs : List Input)
    (h : ∀ p ∈ xs, allowed p) (m : Bool) (d e : Bits) (y z : R) :
    (∑ s : Fin 2132 → Bool,
      Physical.execute program (extendRecord s) m (prepare ψ xs y) d *
      conj (Physical.execute program (extendRecord s) m (prepare ψ xs z) e)) =
        target ψ xs y d * conj (target ψ xs z e) := by
  have norm : ‖factor‖^2 = (1/2:ℝ)^2132 :=
    record_probability.trans (congrArg (fun k : ℕ => (1/2:ℝ)^k) resources.2)
  simp only [primitive_superposition ψ xs h]
  exact collapse 2132 factor _ _ norm

#print axioms primitive_valid
#print axioms primitive_charges
#print axioms primitive_arctangent
#print axioms primitive_superposition
#print axioms primitive_trace
end WideAtan
