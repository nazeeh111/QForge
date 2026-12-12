import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exact complex columns of the local gate dictionary. Integer arithmetic
in the basis 1, ω, ω², ω³ is reduced by the kernel. Every H contributes
a denominator √2. No matrix columns are compared up to phase.
-/
namespace LocalGates

open Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

noncomputable def root : ℂ := Complex.exp ((π:ℂ) * Complex.I / 4)
noncomputable def hden : ℂ := (Real.sqrt 2:ℝ)

theorem fourth : root ^ 4 = -1 := by
  rw [root, ← Complex.exp_nat_mul]
  rw [show ((4:ℕ):ℂ) * ((π:ℂ)*Complex.I/4) = π*Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem phases : root ^ 2 = Complex.I ∧ root ^ 6 = -Complex.I ∧ root ^ 7 = root⁻¹ := by
  have two : root ^ 2 = Complex.I := by
    rw [root, ← Complex.exp_nat_mul]
    rw [show ((2:ℕ):ℂ)*((π:ℂ)*Complex.I/4) = π/2*Complex.I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  refine ⟨two, ?_, ?_⟩
  · rw [show (6:ℕ) = 4+2 by decide, pow_add, fourth, two, neg_one_mul]
  · have hn : root ≠ 0 := Complex.exp_ne_zero _
    calc
      root^7 = root^7 * (root * root⁻¹) := by rw [mul_inv_cancel₀ hn, mul_one]
      _ = (root^4)^2 * root⁻¹ := by ring
      _ = root⁻¹ := by rw [fourth]; ring

theorem square : hden^2 = 2 := by
  unfold hden
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem hne : hden ≠ 0 := by
  intro h
  have := square
  norm_num [h] at this

structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

def scalar (x : ℤ) : Coeff := ⟨x,0,0,0⟩
def plus (x y : Coeff) : Coeff := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def minus (x y : Coeff) : Coeff := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

def rotate (x : Coeff) : ℕ → Coeff
  | 0 => x
  | n+1 =>
    let v := rotate x n
    ⟨-v.d,v.a,v.b,v.c⟩

noncomputable def value (x : Coeff) : ℂ :=
  x.a + x.b*root + x.c*root^2 + x.d*root^3

@[simp] theorem value_scalar (x : ℤ) : value (scalar x) = (x:ℂ) := by
  simp [value,scalar]

@[simp] theorem value_plus (x y : Coeff) : value (plus x y) = value x + value y := by
  simp only [value,plus,Int.cast_add]
  ring

@[simp] theorem value_minus (x y : Coeff) : value (minus x y) = value x - value y := by
  simp only [value,minus,Int.cast_sub]
  ring

theorem value_rotate (x : Coeff) (n : ℕ) :
    value (rotate x n) = root^n * value x := by
  induction n with
  | zero => simp [rotate]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← ih, rotate]
    generalize rotate x n = y
    simp only [value,Int.cast_neg]
    rw [show root * ((y.a:ℂ)+y.b*root+y.c*root^2+y.d*root^3) =
      y.a*root+y.b*root^2+y.c*root^3+y.d*root^4 by ring, fourth]
    ring

inductive Op where
  | x (t : ℕ)
  | cx (c t : ℕ)
  | phase (t n : ℕ)
  | h (t : ℕ)
deriving DecidableEq

def flip (i t : ℕ) := i ^^^ (2^t)

def step (q : ℕ → Coeff) (g : Op) (j : ℕ) : Coeff :=
  match g with
  | .x t => q (flip j t)
  | .cx c t => if j.testBit c then q (flip j t) else q j
  | .phase t n => if j.testBit t then rotate (q j) n else q j
  | .h t => if j.testBit t then minus (q (flip j t)) (q j)
             else plus (q j) (q (flip j t))

/-- The usual action on complex amplitudes, with ω^7 for the inverse T. -/
noncomputable def act (q : ℕ → ℂ) (g : Op) (j : ℕ) : ℂ :=
  match g with
  | .x t => q (flip j t)
  | .cx c t => if j.testBit c then q (flip j t) else q j
  | .phase t n => if j.testBit t then root^n * q j else q j
  | .h t => if j.testBit t then (q (flip j t) - q j) / hden
             else (q j + q (flip j t)) / hden

def had : Op → ℕ
  | .h _ => 1
  | _ => 0

theorem exact_step (g : Op) (p : ℕ → Coeff) (q : ℕ → ℂ) (k : ℂ)
    (hp : ∀ i, value (p i) = k*q i) (j : ℕ) :
    value (step p g j) = (k*hden^had g)*act q g j := by
  cases g with
  | x => simp [step,act,had,hp]
  | cx c t =>
    by_cases h : j.testBit c <;> simp [step,act,had,hp,h]
  | phase t n =>
    by_cases h : j.testBit t <;> simp [step,act,had,hp,h,value_rotate]
    ring
  | h t =>
    by_cases h : j.testBit t <;> simp [step,act,had,hp,h,mul_assoc, mul_div_cancel₀ _ hne]
    all_goals ring

theorem exact_run (gs : List Op) (p : ℕ → Coeff) (q : ℕ → ℂ) (k : ℂ)
    (hp : ∀ i, value (p i) = k*q i) (j : ℕ) :
    value (gs.foldl step p j) = (k*hden^(gs.map had).sum)*gs.foldl act q j := by
  induction gs generalizing p q k with
  | nil => simp [hp]
  | cons g gs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,pow_add]
    rw [ih (step p g) (act q g) _ (exact_step g p q k hp)]
    ring

inductive Macro where
  | x | cx | ccx | r0 | r1 | make
deriving DecidableEq

def gates : Macro → List Op
  | .x => [.x 0]
  | .cx => [.cx 0 1]
  | .ccx => [.h 2, .cx 1 2, .phase 2 7, .cx 0 2, .phase 2 1, .cx 1 2, .phase 2 7, .cx 0 2,
    .phase 1 1, .phase 2 1, .h 2, .cx 0 1, .phase 0 1, .phase 1 7, .cx 0 1]
  | .r0 => [.phase 2 6, .h 2, .cx 1 2, .phase 2 7, .cx 0 2, .phase 2 1, .cx 1 2, .phase 2 7,
    .cx 0 2, .phase 2 1, .h 2, .phase 2 2]
  | .r1 => [.phase 2 6, .h 2, .phase 2 7, .cx 0 2, .phase 2 1, .cx 1 2, .phase 2 7, .cx 0 2,
    .phase 2 1, .cx 1 2, .h 2, .phase 2 2]
  | .make => [.h 2, .cx 1 2, .phase 2 7, .cx 0 2, .phase 2 1, .cx 1 2, .phase 2 7, .cx 0 2,
    .phase 2 1, .h 2, .phase 2 2]

def mulBits (i : ℕ) := i.testBit 0 && i.testBit 1

def output (m : Macro) (i : ℕ) : ℕ :=
  match m with
  | .x => flip i 0
  | .cx => if i.testBit 0 then flip i 1 else i
  | _ => if mulBits i then flip i 2 else i

def negative (m : Macro) (i : ℕ) : Bool :=
  match m with
  | .r0 => mulBits i && i.testBit 2
  | .r1 => mulBits i && !(i.testBit 2)
  | _ => false

def weight : Macro → ℤ
  | .x | .cx => 1
  | _ => 2

def basis (i j : ℕ) := scalar (if i=j then 1 else 0)
def expected (m : Macro) (i j : ℕ) : ℤ :=
  if j = output m i then (if negative m i then -weight m else weight m) else 0

def columns (m : Macro) :=
  (List.range (if m = .make then 4 else 8)).all fun i =>
    (List.range 8).all fun j =>
      decide ((gates m).foldl step (basis i) j = scalar (expected m i j))

theorem accepted (m : Macro) : columns m = true := by
  cases m <;> decide +kernel

theorem scale (m : Macro) : hden ^ ((gates m).map had).sum = (weight m:ℂ) := by
  cases m <;> norm_num [gates,had,weight,square]

/-- Equality of complex columns on all allowed inputs, including signs.
For a four-T AND the target is required to be zero. -/
theorem exact_columns (m : Macro) (i j : ℕ)
    (hi : i < if m = .make then 4 else 8) (hj : j < 8) :
    (gates m).foldl act (fun a => if i=a then 1 else 0) j =
      if j = output m i then (if negative m i then -1 else 1) else 0 := by
  have h := accepted m
  simp only [columns,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have base (a : ℕ) : value (basis i a) = 1 * (if i=a then (1:ℂ) else 0) := by
    by_cases e : i=a <;> simp [basis,e]
  have e := exact_run (gates m) (basis i) (fun a => if i=a then 1 else 0) 1 base j
  rw [h i hi j hj, value_scalar, one_mul, scale] at e
  have hn : (weight m:ℂ) ≠ 0 := by cases m <;> norm_num [weight]
  apply mul_left_cancel₀ hn
  rw [← e]
  by_cases a : j = output m i <;> by_cases b : negative m i <;> simp [a,b,expected]

def code (b : Bool) : ℕ := if b then 1 else 0

/-- Project the Hadamard on a known bit f onto result m. The conditional
sign removes the relative phase. Reset leaves the target at zero. -/
theorem erase (f m : Bool) :
    (if m && f then (-1:ℂ) else 1) *
      act (fun j => if j = code f then 1 else 0) (.h 0) (code m) = 1/hden ∧
      (m ^^ m) = false := by
  cases f <;> cases m <;> norm_num [code,act,flip,div_eq_mul_inv,
    show (1:ℕ).testBit 0 = true by decide,
    show ((1:ℕ) ^^^ 1) = 0 by decide]

#print axioms phases
#print axioms exact_columns
#print axioms erase
end LocalGates
