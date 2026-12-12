import WireRipple
import Mathlib.Data.List.Induction

/-! Modular addition, including destinations narrower or wider than the
source. The padding is a live register and is returned unchanged. -/
namespace Wires
open QForge

def wide (s d : List ℕ) (c : ℕ) : Code :=
  let n := d.length - 1
  ripple (s.take n) d c ++ [.cx ((s.drop n).headD 0) ((d.drop n).headD 0)]

theorem wide_ok (s d : List ℕ) (c : ℕ) (x y : ℤ) (w : Bool)
    (hn : d.length ≤ s.length) (hp : 0 < d.length) :
    Flow (wide s d c) (reg s x + reg d y + bit c w)
      (reg s x + reg d (y+x+val w) + bit c w) false := by
  induction d using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton d b _ =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hn
    let n := d.length
    let t := s.take n
    have ht : t.length = n := by simp [t,n]; omega
    obtain ⟨a, l, ha⟩ : ∃ a l, s.drop n = a::l := by
      cases he : s.drop n with
      | nil =>
        have hh := congrArg List.length he
        simp only [List.length_drop, List.length_nil, n] at hh
        omega
      | cons a l => exact ⟨a,l,rfl⟩
    have src : reg s x = reg t (x % 2^n) +
        (bit a (low (x / 2^n)) + reg l (x / 2^n / 2)) := by
      rw [← ht, reg_mod, ht, ← reg_cons, ← ha]
      have eq := reg_append (s.take n) (s.drop n) x
      rw [List.take_append_drop, show (s.take n).length = n from ht] at eq
      exact eq
    have pos : (0:ℤ) < 2^n := Int.pow_pos (by decide)
    have f := ripple_ok t (d++[b]) c (x%2^n) y w (by simp [ht,n])
      (by rw [ht]; exact ⟨Int.emod_nonneg _ (ne_of_gt pos), Int.emod_lt_of_pos _ pos⟩)
    let z := x%2^n + y + val w
    have dst : reg (d++[b]) z = reg d z + bit b (low (z / 2^n)) := by
      rw [reg_append,reg_single]
    have out : reg (d++[b]) (y+x+val w) =
        reg d z + bit b (low (z / 2^n) ^^ low (x / 2^n)) := by
      have eq : y+x+val w = z + 2^n*(x/2^n) := by
        unfold z
        have hh := Int.emod_add_mul_ediv x (2^n)
        omega
      rw [eq, show n=d.length from rfl, reg_join, reg_single, low_add]
    have g := f.frame (bit a (low (x/2^n)) + reg l (x/2^n/2))
    have h := (Flow.cx a b (low (x/2^n)) (low (z/2^n))).frame
      (reg t (x%2^n) + reg l (x/2^n/2) + bit c w + reg d z)
    have r := g.link h (by rw [dst]; ac_rfl)
    rw [src, out]
    simp only [wide, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.add_sub_cancel, List.drop_left, List.headD_cons]
    rw [show s.drop d.length = a::l from ha, List.headD_cons]
    exact r.arrange (by ac_rfl) (by ac_rfl)

def padded (s spare d : List ℕ) (c : ℕ) : Code :=
  ripple (s ++ spare) d c ++ back (ripple spare (d.drop s.length) c)

theorem padded_ok (s spare d : List ℕ) (c : ℕ) (x r y : ℤ)
    (hn : d.length = s.length + spare.length + 1)
    (hx : 0 ≤ x ∧ x < 2^s.length) :
    Flow (padded s spare d c) (reg s x + reg spare r + reg d y + bit c false)
      (reg s x + reg spare r + reg d (y+x) + bit c false) false := by
  let m : ℤ := 2^s.length
  let k : ℤ := 2^spare.length
  let u := r%k
  let z := y+x
  let lo := d.take s.length
  let hi := d.drop s.length
  have hm : 0 < m := Int.pow_pos (by decide)
  have hk : 0 < k := Int.pow_pos (by decide)
  have hu : 0 ≤ u ∧ u < k :=
    ⟨Int.emod_nonneg _ (ne_of_gt hk), Int.emod_lt_of_pos _ hk⟩
  have hl : lo.length = s.length := by simp [lo]; omega
  have sl : lo ++ hi = d := List.take_append_drop _ _
  have eh : hi.length = spare.length+1 := by simp [hi,hn]; omega
  have src : reg (s++spare) (x+m*u) = reg s x + reg spare r := by
    rw [show m = (2:ℤ)^s.length from rfl, reg_join, Int.ediv_eq_zero_of_lt hx.1 hx.2, zero_add]
    exact congrArg _ (reg_mod spare r)
  have dst : reg d (x+m*u+y+val false) =
      reg lo z + reg hi (u+z/m+val false) := by
    rw [← sl, show x+m*u+y+val false = z + 2^lo.length*u by
      rw [hl]; unfold m z val; simp; ring, reg_join, hl]
    simp [val, m, add_comm]
  have out : reg d (y+x) = reg lo z + reg hi (z/m) := by
    rw [← sl, reg_append, hl]
  have hr : 0 ≤ x+m*u ∧ x+m*u < 2^(s++spare).length := by
    rw [List.length_append, pow_add]
    have h1 := Int.mul_nonneg (le_of_lt hm) hu.1
    have h2 := Int.mul_le_mul_of_nonneg_left (show u+1 ≤ k by omega) (le_of_lt hm)
    rw [mul_add,mul_one] at h2
    change 0 ≤ x+m*u ∧ x+m*u < m*k
    change 0 ≤ x ∧ x < m at hx
    omega
  have f := ripple_ok (s++spare) d c (x+m*u) y false (by simp [hn]) hr
  rw [src, dst] at f
  have g := (ripple_ok spare hi c u (z/m) false eh hu).rev
  rw [show reg spare u = reg spare r from reg_mod _ _] at g
  have both := f.link (g.frame (reg lo z + reg s x)) (by ac_rfl)
  rw [out]
  exact both.arrange rfl (by ac_rfl)

#print axioms wide_ok
#print axioms padded_ok
end Wires
