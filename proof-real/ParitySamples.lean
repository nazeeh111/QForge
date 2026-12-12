import ParityTruth

/-! Parallel samples at every ordered pair of singleton words, with the
last singleton equal to zero. The lane indexing needs no division. -/
namespace Parity
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 11000

def lane (i j : Test) : Nat := 101*i.val+j.val
def Samples (f : Form) (mask : Nat) : Prop :=
  ∀ i j, mask.testBit (lane i j) = f (sample i j)

def rows (v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => v ||| (rows v n <<< 101)

theorem read_rows (v : Nat) (hv : v < 2^101) (n a b : Nat) (ha : a < n) (hb : b < 101) :
    (rows v n).testBit (101*a+b) = v.testBit b := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [rows,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases a with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,decide_eq_false (show ¬b ≥ 101 by omega),
        Bool.false_and,Bool.or_false]
    | succ a =>
      have hp : v < 2^(101*(a+1)+b) :=
        Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hp, Bool.false_or,decide_eq_true (by omega),Bool.true_and,
        show 101*(a+1)+b-101 = 101*a+b by omega,ih a (by omega)]

theorem repeated (n k : Nat) : rows 1 n <<< k = rows (2^k) n := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,Nat.shiftLeft_or_distrib,Nat.one_shiftLeft,← Nat.shiftLeft_add,
        Nat.add_comm 101 k,Nat.shiftLeft_add,ih,rows]

def stripes : Nat := rows 1 101

def packedWire (k : Wire) : Nat :=
  ((2^101-1) <<< (101*k.val)) ^^^ (stripes <<< k.val)

def highs : Nat := 2^10201 - 1

theorem wire_ok (k : Wire) : Samples (fun q => q k) (packedWire k) := by
  intro i j
  have hv : 2^k.val < 2^101 := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold packedWire lane stripes
  rw [repeated]
  rw [Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    read_rows _ hv 101 i.val j.val i.isLt j.isLt,Nat.testBit_two_pow]
  have eq : (decide (101*i.val+j.val ≥ 101*k.val) &&
      decide (101*i.val+j.val-101*k.val < 101)) = decide (i.val=k.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  have swap : decide (k.val = j.val) = decide (j.val = k.val) := by
    simp [eq_comm]
  rw [eq,swap]
  rfl

theorem yes_ok : Samples (fun _ => true) highs := by
  intro i j
  unfold highs lane
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]

theorem no_ok : Samples (fun _ => false) 0 := by
  intro i j
  simp

theorem xor_ok {f g : Form} {a b : Nat} (hf : Samples f a) (hg : Samples g b) :
    Samples (fun x => f x ^^ g x) (a ^^^ b) := by
  intro i j
  rw [Nat.testBit_xor,hf i j,hg i j]

theorem and_ok {f g : Form} {a b : Nat} (hf : Samples f a) (hg : Samples g b) :
    Samples (fun x => f x && g x) (a &&& b) := by
  intro i j
  rw [Nat.testBit_and,hf i j,hg i j]

theorem recover {f g : Form} {a b : Nat} (hf : Quad f) (hg : Quad g)
    (ha : Samples f a) (hb : Samples g b) (eq : a=b) : f=g := by
  apply determine hf hg
  intro i j
  rw [← ha i j,← hb i j,eq]

#print axioms recover
end Parity
