import PrimitiveNorm
import SmallPhysical
import Mathlib.Data.Nat.ModEq

/-! A full norm calculation for the checked lookup backend, with no
restriction on the accuracy domain needed for reversibility. -/
namespace Physical
open QForge Branch
open LocalGates (hden)
open WideAtan (on_support totalMass probability_sum)
set_option maxHeartbeats 2500000

theorem number_ext {k x y : ℕ} (hx : x < 2^k) (hy : y < 2^k)
    (h : ∀ i < k, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact h i hi
  · have e : 2^k ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx e),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy e)]

theorem word_inj {k u v s t : ℕ} (hu : u < 2^k) (hv : v < 2^k)
    (hs : s < 2^k) (ht : t < 2^k) (he : word k u s = word k v t) :
    u = v ∧ s = t := by
  constructor
  · apply number_ext hu hv
    intro i hi
    simpa [word,show ¬k+i<k by omega,show k+i<2*k by omega] using congrFun he (k+i)
  · apply number_ext hs ht
    intro i hi
    simpa [word,hi] using congrFun he i

theorem src_inj (k : ℕ) : Function.Injective (@srcPair k) := by
  intro p q he
  obtain ⟨x,b⟩ := word_inj p.1.isLt q.1.isLt p.2.isLt q.2.isLt he
  exact Prod.ext (Fin.ext x) (Fin.ext b)

theorem dst_inj (k : ℕ) (table : List ℕ) : Function.Injective (@dstPair k table) := by
  intro p q he
  unfold dstPair at he
  have h : 0 < 2^k := pow_pos (by decide) _
  obtain ⟨x,b⟩ := word_inj p.1.isLt q.1.isLt (Nat.mod_lt _ h) (Nat.mod_lt _ h) he
  rw [x] at b
  have e : p.2.val % 2^k = q.2.val % 2^k :=
    Nat.ModEq.add_right_cancel' (n := 2^k) (table.getD q.1.val 0) b
  rw [Nat.mod_eq_of_lt p.2.isLt,Nat.mod_eq_of_lt q.2.isLt] at e
  exact Prod.ext (Fin.ext x) (Fin.ext e)

variable {R : Type} [Fintype R]

theorem verified_mass {k n : ℕ} {gs : List Gate} {table : List ℕ}
    (h : Implements k n gs table) (ψ : Pair k → R → ℂ) (xs : List (Pair k))
    (hn : xs.Nodup) (r : Bits) (m : Bool) :
    totalMass (fun y => execute (primitives gs) r m (combine ψ xs srcPair y)) =
      (1/2:ℝ)^(gs.map Gate.measures).sum * totalMass (combine ψ xs srcPair) := by
  have src := on_support srcPair xs hn (src_inj k).injOn ψ 1 (combine ψ xs srcPair)
    (by intro y d; rw [one_mul]; rfl)
  have dst := on_support (dstPair table) xs hn (dst_inj k table).injOn ψ
    ((1/hden)^(gs.map Gate.measures).sum)
    (fun y => execute (primitives gs) r m (combine ψ xs srcPair y))
    (fun y d => verified_wave h ψ xs r m d y)
  have norm (j : ℕ) : ‖(1/hden)^j‖^2 = (1/2:ℝ)^j := by
    rw [← norm_pow,← pow_mul, mul_comm j, pow_mul, div_pow, one_pow,
      LocalGates.square, norm_pow]
    norm_num
  rw [dst,src,norm,norm_one,one_pow,one_mul]

theorem verified_normalized {k n : ℕ} {gs : List Gate} {table : List ℕ}
    (h : Implements k n gs table) (ψ : Pair k → R → ℂ) (xs : List (Pair k))
    (hn : xs.Nodup) (hm : totalMass (combine ψ xs srcPair) = 1) (m : Bool) :
    (∑ s : Fin (gs.map Gate.measures).sum → Bool, totalMass (fun y =>
      execute (primitives gs) (WideAtan.extendRecord s) m (combine ψ xs srcPair y))) = 1 := by
  simp only [verified_mass h ψ xs hn,hm,mul_one]
  exact probability_sum _

#print axioms verified_mass
#print axioms verified_normalized
end Physical
