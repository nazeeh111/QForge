import WireCertified
import WireLegal
import WireBranch

/-!
A branch is an actual list of projected gate columns, including its scalar.
The amplitude theorem permits repeated inputs, arbitrary complex weights and
arbitrary reference components. The computational basis map is independent of
the measurement stream. No sign can depend on the input or accumulator.
-/
namespace WideAtan
open QForge Wires AtanChord CheckedAtan
set_option maxHeartbeats 2000000

theorem legal : circuit.all (Gate.legal 100) = true := by
  apply (oracle 0 0 (by decide)).legal (initial_distinct 0 0)
  intro j hj
  simp only [keys,initial,Multiset.map_add,reg_indices,Multiset.mem_add,
    acc,data,aux,Multiset.mem_coe,List.mem_range,List.mem_range'] at hj
  rcases hj with (h|⟨i,h,k⟩)|⟨i,h,k⟩ <;> omega

abbrev Input := ℤ × ℕ
def allowed (p : Input) : Prop := (-8388608 ≤ p.1 ∧ p.1 ≤ 8388608) ∧ p.2 < 33554432
def startState (p : Input) := basis 25 (enc p.1) p.2
def finalState (p : Input) := run scalar circuit (startState p)
def ideal (p : Input) :=
  word 25 (enc p.1) ((p.2 + enc (signedCode coefficients p.1)) % 33554432)

def measurements := (circuit.map Gate.measures).sum
noncomputable def factor := (1/LocalGates.hden)^measurements
noncomputable def coefficient (p : Input) := Branch.spin (finalState p).sign * factor

theorem scalar_ok (p : Input) (hp : allowed p) :
    Valid 100 (finalState p) (ideal p) := circuit_correct _ _ hp.1 hp.2

theorem coefficient_ok (p : Input) (hp : allowed p) : coefficient p = factor := by
  rw [coefficient,(scalar_ok p hp).2.1, show Branch.spin false = 1 from rfl, one_mul]

theorem exact_branch (p : Input) (hp : allowed p) (r : Branch.Bits) :
    Branch.Evolves circuit (startState p).wire (finalState p).wire r (coefficient p) ∧
    ∀ j < 100, (finalState p).wire j = ideal p j := by
  have h := scalar_ok p hp
  have g := Branch.record circuit (startState p) r h.1
  rw [show (startState p).sign = false from rfl, Bool.false_xor] at g
  exact ⟨g,h.2.2⟩

def hit (q dst : Branch.Bits) := (List.range 100).all (fun j => q j == dst j)
def amplitudeAt {R : Type} (ψ : Input → R → ℂ) (dst : Branch.Bits) (z : R)
    (column : Input → Branch.Bits) (gain : Input → ℂ) (xs : List Input) : ℂ :=
  (xs.map fun p => if hit (column p) dst then gain p * ψ p z else 0).sum

/-- Equality of the unnormalized post-measurement amplitudes at every
destination, with arbitrary reference amplitudes and every outcome record. -/
theorem coherent {R : Type} (ψ : Input → R → ℂ) (xs : List Input)
    (h : ∀ p ∈ xs, allowed p) (r dst : Branch.Bits) (z : R) :
    (∀ p ∈ xs, Branch.Evolves circuit (startState p).wire (finalState p).wire r (coefficient p)) ∧
    amplitudeAt ψ dst z (fun p => (finalState p).wire) coefficient xs =
      factor * amplitudeAt ψ dst z ideal (fun _ => 1) xs := by
  refine ⟨fun p hp => (exact_branch p (h p hp) r).1, ?_⟩
  unfold amplitudeAt
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp := h p (by simp)
    have he : hit (finalState p).wire dst = hit (ideal p) dst := by
      apply Bool.eq_iff_iff.mpr
      simp only [hit, List.all_eq_true, List.mem_range]
      have eq := (exact_branch p hp r).2
      exact ⟨fun t j hj => by rw [← eq j hj]; exact t j hj,
        fun t j hj => by rw [eq j hj]; exact t j hj⟩
    have hh := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons, mul_add,hh,he,
      coefficient_ok p hp]
    cases hit (ideal p) dst <;> simp

theorem record_probability : ‖factor‖^2 = (1/2:ℝ)^measurements := by
  rw [factor,← norm_pow,← pow_mul, mul_comm measurements, pow_mul, div_pow, one_pow,
    LocalGates.square, norm_pow]
  norm_num

#print axioms legal
#print axioms exact_branch
#print axioms coherent
#print axioms record_probability
end WideAtan
