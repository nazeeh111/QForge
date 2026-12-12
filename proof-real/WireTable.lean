import WireEnds
import WireProduct

/-! The 38 output bits for the QROM are the high 25 product bits followed
by the slope. Ten low product wires serve as selectors. Wire 60 is idle. -/
namespace WideAtan
open Wires
set_option maxHeartbeats 1800000

def bank (v : ℕ) (b z : ℤ) :=
  reg (high ++ slopeReg) z + (reg addr (v/8192:ℕ) + reg (List.range' 50 10) 0) +
  (reg offs v + reg acc b + bit 60 false + bit 99 false)

def packedRow (a B : ℤ) := a%68719476736/2048 + 33554432*B

theorem mag_cut (v : ℕ) : reg mag v = reg offs v + reg addr (v/8192:ℕ) := by
  have t := cut offs addr 8192 (by decide) v
  rw [show (v:ℤ)/8192 = ((v/8192:ℕ):ℤ) by omega] at t
  exact t

theorem empty_bank (v : ℕ) (b : ℤ) : bank v b 0 = clean v b := by
  have h : reg aux 0 = reg (List.range' 50 10) 0 +
      (bit 60 false + (reg (high ++ slopeReg) 0 + bit 99 false)) := by
    have g := reg_append (List.range' 50 10) (60::((high ++ slopeReg) ++ [99])) 0
    rw [Int.zero_ediv,reg_cons 60, show (0:ℤ)/2=0 by decide,reg_append (high++slopeReg),
        Int.zero_ediv,reg_single,show low 0 = false by decide] at g
    exact g
  unfold clean bank
  rw [h,mag_cut]
  ac_rfl

theorem full_bank (v : ℕ) (b a B : ℤ) (ha : a%2048=0) :
    bank v b (packedRow a B) = loaded v b a B := by
  let z := a%68719476736/2048
  have zz : z/33554432 = 0 := by unfold z; omega
  have h1 : reg (high++slopeReg) (packedRow a B) = reg high z + reg slopeReg B := by
    have g := reg_join high slopeReg z B
    rw [show (2:ℤ)^high.length=33554432 by decide,zz,zero_add] at g
    exact g
  have h2 : reg prodReg a = reg (List.range' 50 10) 0 + bit 60 false + reg high z := by
    have g := cut (List.range' 50 10 ++ [60]) high 2048 (by decide) (a%68719476736)
    have h : reg (List.range' 50 10 ++ [60]) (a%68719476736) =
        reg (List.range' 50 10 ++ [60]) 0 := by
      apply reg_eq
      change (a%68719476736)%2048 = (0:ℤ)%2048
      omega
    rw [h,reg_append (List.range' 50 10) [60],Int.zero_ediv,reg_single,
      show low 0=false by decide] at g
    rw [← reg_mod prodReg,show (2:ℤ)^prodReg.length=68719476736 by decide]
    exact g
  unfold bank loaded
  rw [h1,h2,mag_cut]
  ac_rfl

def lookup (f : ℤ → ℤ) :=
  visit addr.reverse (high ++ slopeReg) (List.range' 50 10) none f

theorem traverse (v : ℕ) (b : ℤ) (f : ℤ → ℤ) (g : Bool) (hv : v ≤ 8388608) :
    Flow (lookup f) (bank v b (if g then f (v/8192:ℕ) else 0))
      (bank v b (if !g then f (v/8192:ℕ) else 0)) false := by
  have h := (visit_ok addr.reverse (high++slopeReg) (List.range' 50 10) none f true g
    (v/8192:ℕ) 0 (by rw [show addr.reverse.length=11 by decide]; omega)
      (by decide)).frame (reg offs v + reg acc b + bit 60 false + bit 99 false)
  simp only [List.reverse_reverse,own,enable,slot,if_true,add_zero] at h
  exact h

theorem both_lookups (v : ℕ) (b a B : ℤ) (f : ℤ → ℤ) (hv : v ≤ 8388608)
    (he : f (v/8192:ℕ) = packedRow a B) (ha : a%2048=0) :
    Flow (lookup f) (clean v b) (loaded v b a B) false ∧
    Flow (lookup f) (loaded v b a B) (clean v b) false := by
  have l := traverse v b f false hv
  have r := traverse v b f true hv
  simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, if_true, if_false, he,
    full_bank v b a B ha, empty_bank] at l r
  exact ⟨l,r⟩

#print axioms both_lookups
end WideAtan
