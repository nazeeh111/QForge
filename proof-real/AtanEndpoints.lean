import AtanChord
/-!
Endpoint propagation uses units of 2^-46. Each successive difference
costs at most two integer units, including both truncations.
-/
noncomputable section
namespace AtanChord
open Real
set_option maxHeartbeats 1400000

theorem quotient (m n : ℕ) (hn : 0 < n) :
    ((m/n:ℕ):ℝ)*n ≤ m ∧ (m:ℝ) < (((m/n:ℕ):ℝ)+1)*n := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self m n
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ m hn

def increment (j : ℕ) : ℕ :=
  let q := 1048576 + j*(j+1)
  70368744177664*1024*(3*q^2-1048576) / (3*q^3)

theorem increment_bounds (j : ℕ) :
    (increment j : ℝ) ≤ 70368744177664 * arctan (delta j) ∧
    70368744177664 * arctan (delta j) ≤ (increment j : ℝ) + 2 := by
  let q := 1048576 + j*(j+1)
  have lq : 1048576 ≤ q := Nat.le_add_right _ _
  have pq : 0 < q := by omega
  have ps : 1048576 ≤ 3*q^2 := by nlinarith
  have bb := quotient (70368744177664*1024*(3*q^2-1048576)) (3*q^3) (by positivity)
  change ((increment j : ℝ) * ((↑(3*q^3:ℕ)):ℝ) ≤ _) ∧
    (_ < ((increment j : ℝ)+1) * ((↑(3*q^3:ℕ)):ℝ)) at bb
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ps] at bb
  push_cast at bb
  have dq : delta j = 1024/(q:ℝ) := by unfold delta q; push_cast; rfl
  have qp : 0 < (q:ℝ) := by positivity
  have ql : (1048576:ℝ) ≤ q := by exact_mod_cast lq
  have a : 0 ≤ delta j := by rw [dq]; positivity
  have b : delta j ≤ 1/1024 := by rw [dq, div_le_iff₀ qp]; linarith
  have pow := pow_le_pow_left₀ a b 5
  have small := short (delta j) a
  let r := 70368744177664 * (delta j - (delta j)^3/3)
  have ra : (increment j:ℝ) ≤ r := by
    unfold r
    rw [dq]
    field_simp
    linarith only [bb.1]
  have rb : r < (increment j:ℝ) + 1 := by
    unfold r
    rw [dq]
    field_simp
    linarith only [bb.2]
  unfold r at ra rb
  constructor <;> linarith only [small.1, small.2, pow, ra, rb]

def Encloses (j a : ℕ) : Prop :=
  (a:ℝ) ≤ 70368744177664 * arctan ((j:ℝ)/1024) ∧
  70368744177664 * arctan ((j:ℝ)/1024) ≤ a + 2*(j:ℝ)

theorem start : Encloses 0 0 := by norm_num [Encloses, arctan_zero]

theorem advance (j a : ℕ) (h : Encloses j a) :
    Encloses (j+1) (a+increment j) := by
  have i := increment_bounds j
  unfold Encloses at *
  push_cast
  rw [step j (by positivity)]
  constructor <;> linarith

end AtanChord
