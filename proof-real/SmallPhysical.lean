import PrimitiveOracle
import Examples
import QForge.Asin
import QForge.Atan

/-!
Physical execution for the two smaller checked examples. The circuit
and table used by the certificate are the actual definitions imported
from the six-bit library. The real error proof checks the same table.
-/
namespace Physical
open QForge Branch Enclosures
open LocalGates (hden)
open scoped ComplexConjugate

set_option maxHeartbeats 2200000
set_option maxRecDepth 60000

theorem verified_column {k n : ℕ} {p : List Gate} {table : List ℕ}
    (h : Implements k n p table) (x b : ℕ) (hx : x < 2^k) (hb : b < 2^k)
    (r : Bits) (m : Bool) (a : ℂ) :
    execute (primitives p) r m (ket (word k x b) a) =
      ket (word k x ((b + table.getD x 0) % 2^k))
        (a * (1/hden)^(p.map Gate.measures).sum) := by
  have hl : p.all (Gate.legal n) = true := List.all_eq_true.mpr h.2.1
  have valid := h.2.2.2.2 x b hx hb
  have e := column (Branch.record p (basis k x b) r valid.1) hl m a
  have wires : (run scalar p (basis k x b)).wire =
      word k x ((b + table.getD x 0) % 2^k) := by
    funext j
    by_cases hj : j < n
    · exact valid.2.2 j hj
    · rw [keep_frame hl _ _ (Nat.le_of_not_gt hj)]
      have hn := h.1
      have h₁ : ¬j < k := by omega
      have h₂ : ¬j < 2*k := by omega
      simp [basis,word,h₁,h₂]
  rw [wires,valid.2.1,show (basis k x b).sign = false by rfl,
      Bool.xor_self,show spin false = 1 by rfl,one_mul] at e
  exact e

variable {R : Type}

def srcPair {k : ℕ} (p : Pair k) := word k p.1.val p.2.val

def dstPair {k : ℕ} (table : List ℕ) (p : Pair k) :=
  word k p.1.val ((p.2.val + table.getD p.1.val 0) % 2^k)

noncomputable def combine {k : ℕ} (ψ : Pair k → R → ℂ) (xs : List (Pair k))
    (f : Pair k → Bits) (y : R) : Wave :=
  (xs.map fun p => ket (f p) (ψ p y)).sum

theorem verified_wave {k n : ℕ} {p : List Gate} {table : List ℕ}
    (h : Implements k n p table) (ψ : Pair k → R → ℂ) (xs : List (Pair k))
    (r : Bits) (m : Bool) (d : Bits) (y : R) :
    execute (primitives p) r m (combine ψ xs srcPair y) d =
      (1/hden)^(p.map Gate.measures).sum * combine ψ xs (dstPair table) y d :=
  weighted_sum (primitives p) r m xs _ srcPair (dstPair table) (fun t => ψ t y)
    (fun t _ => verified_column h _ _ t.1.isLt t.2.isLt r m (ψ t y)) d

theorem verified_trace {k n : ℕ} {p : List Gate} {table : List ℕ}
    (h : Implements k n p table) (ψ : Pair k → R → ℂ) (xs : List (Pair k))
    (m : Bool) (d e : Bits) (y z : R) :
    (∑ s : Fin (p.map Gate.measures).sum → Bool,
      execute (primitives p) (WideAtan.extendRecord s) m (combine ψ xs srcPair y) d *
      conj (execute (primitives p) (WideAtan.extendRecord s) m (combine ψ xs srcPair z) e)) =
        combine ψ xs (dstPair table) y d * conj (combine ψ xs (dstPair table) z e) := by
  have norm (j : ℕ) : ‖(1/hden)^j‖^2 = (1/2:ℝ)^j := by
    rw [← norm_pow,← pow_mul, mul_comm j, pow_mul, div_pow, one_pow,
      LocalGates.square, norm_pow]
    norm_num
  simp only [verified_wave h ψ xs]
  exact WideAtan.collapse _ _ _ _ (norm _)

def Realizes6 (fn : ℝ → ℝ) (n : ℕ) (ops : List Instr) (count : ℕ) :=
  ops.all (valid n) = true ∧ total tCost ops = 200 ∧
  total measured ops = count ∧ total conditional ops = 2 * count ∧
  ∀ x : ℤ, -16 ≤ x → x ≤ 16 →
    ∃ z : ℕ, z < 64 ∧ |((decode z : ℝ)/16) - fn ((x:ℝ)/16)| ≤ 3/64 ∧
      ∀ b : ℕ, b < 64 → ∀ r : Bits, ∀ m : Bool, ∀ a : ℂ,
        execute ops r m (ket (word 6 (x%64).toNat b) a) =
          ket (word 6 (x%64).toNat ((b+z)%64)) (a * (1/hden)^count)

theorem realizes {fn : ℝ → ℝ} {n count : ℕ} {gs : List Gate} {table : List ℕ}
    (h : Implements 6 n gs table) (he : Grid fn table)
    (ht : (gs.map Gate.ts).sum = 200) (hm : (gs.map Gate.measures).sum = count) :
    Realizes6 fn n (primitives gs) count := by
  obtain ⟨t,m,c⟩ := charges gs
  refine ⟨all_valid gs n (List.all_eq_true.mpr h.2.1),t.trans ht,m.trans hm,
    c.trans (congrArg (2 * ·) hm),?_⟩
  intro x lo hi
  have hx : (x%64).toNat < 2^6 := by omega
  have hw : (x%64).toNat < table.length := h.2.2.1.symm ▸ hx
  refine ⟨table.getD (x%64).toNat 0,?_,he x lo hi,?_⟩
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hw,Option.getD_some]
    exact h.2.2.2.1 _ (List.getElem_mem hw)
  · intro b hb r m a
    rw [← hm]
    exact verified_column h _ b hx hb r m a

open QForge.Checked_3bc737b18c25ff2d004c in
theorem small_asin : Realizes6 Real.arcsin 22 (primitives circuit) 30 :=
  realizes QForge.Checked_3bc737b18c25ff2d004c.correct asin_grid resources.1 resources.2.1

open QForge.Checked_0eb0386dde69b8f74211 in
theorem small_atan : Realizes6 Real.arctan 20 (primitives circuit) 0 :=
  realizes QForge.Checked_0eb0386dde69b8f74211.correct atan_grid resources.1 resources.2.1

theorem small_lengths :
    (primitives QForge.Checked_3bc737b18c25ff2d004c.circuit).length = 847 ∧
    (primitives QForge.Checked_0eb0386dde69b8f74211.circuit).length = 687 := by
  decide +kernel

#print axioms small_lengths
#print axioms verified_column
#print axioms verified_wave
#print axioms verified_trace
#print axioms small_asin
#print axioms small_atan
end Physical
