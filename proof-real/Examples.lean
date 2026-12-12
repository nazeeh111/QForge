import Enclosures

namespace Enclosures
open Real

def decode (v : Nat) : Int := if v < 32 then Int.ofNat v else Int.ofNat v - 64

def Grid (fn : ℝ → ℝ) (table : List Nat) : Prop :=
  ∀ u : ℤ, -16 ≤ u → u ≤ 16 →
    |((decode (table.getD (u % 64).toNat 0) : ℝ) / 16) - fn ((u:ℝ)/16)| ≤ 3/64

theorem negate (fn : ℝ → ℝ) (odd : ∀ r, fn (-r) = -fn r) (a b : ℤ)
    (h : |((b : ℝ)/16) - fn ((a:ℝ)/16)| ≤ 3/64) :
    |(((-b : ℤ) : ℝ)/16) - fn (((-a : ℤ) : ℝ)/16)| ≤ 3/64 := by
  rw [Int.cast_neg, Int.cast_neg, neg_div, neg_div, odd, neg_sub_neg, abs_sub_comm]
  exact h

-- 0eb0386dde69b8f7421156c3d98d3ef60658abff9da71a14647cb2db1de6bb4e
def atanTable : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 14, 15, 16, 17, 18, 19, 27, 28, 29, 30, 30, 31, 31, 32, 32, 33, 34, 35, 36, 37, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 51, 52, 52, 53, 54, 55, 55, 56, 56, 57, 58, 59, 60, 61, 62, 63]

private theorem atan_0_0 : |(((0 : ℤ):ℝ)/16) - arctan (((0 : ℤ):ℝ)/16)| ≤ 3/64 := by
  norm_num [Real.arctan_zero]

private theorem atan_1_1 : |(((1 : ℤ):ℝ)/16) - arctan (((1 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_2_2 : |(((2 : ℤ):ℝ)/16) - arctan (((2 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_3_3 : |(((3 : ℤ):ℝ)/16) - arctan (((3 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_4_4 : |(((4 : ℤ):ℝ)/16) - arctan (((4 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_5_5 : |(((5 : ℤ):ℝ)/16) - arctan (((5 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_6_6 : |(((6 : ℤ):ℝ)/16) - arctan (((6 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_7_7 : |(((7 : ℤ):ℝ)/16) - arctan (((7 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_8_7 : |(((7 : ℤ):ℝ)/16) - arctan (((8 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_8_8 : |(((8 : ℤ):ℝ)/16) - arctan (((8 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_9_8 : |(((8 : ℤ):ℝ)/16) - arctan (((9 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_10_9 : |(((9 : ℤ):ℝ)/16) - arctan (((10 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_11_9 : |(((9 : ℤ):ℝ)/16) - arctan (((11 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_11_10 : |(((10 : ℤ):ℝ)/16) - arctan (((11 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_12_10 : |(((10 : ℤ):ℝ)/16) - arctan (((12 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_13_11 : |(((11 : ℤ):ℝ)/16) - arctan (((13 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_14_11 : |(((11 : ℤ):ℝ)/16) - arctan (((14 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_14_12 : |(((12 : ℤ):ℝ)/16) - arctan (((14 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_15_12 : |(((12 : ℤ):ℝ)/16) - arctan (((15 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_16_12 : |(((12 : ℤ):ℝ)/16) - arctan (((16 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem atan_16_13 : |(((13 : ℤ):ℝ)/16) - arctan (((16 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply atanBox <;> norm_num [sl, su, cl, cu, lo, hi]

theorem atan_grid : Grid arctan atanTable := by
  intro u ha hb
  interval_cases u
  · exact negate arctan Real.arctan_neg 16 13 atan_16_13
  · exact negate arctan Real.arctan_neg 15 12 atan_15_12
  · exact negate arctan Real.arctan_neg 14 12 atan_14_12
  · exact negate arctan Real.arctan_neg 13 11 atan_13_11
  · exact negate arctan Real.arctan_neg 12 10 atan_12_10
  · exact negate arctan Real.arctan_neg 11 9 atan_11_9
  · exact negate arctan Real.arctan_neg 10 9 atan_10_9
  · exact negate arctan Real.arctan_neg 9 8 atan_9_8
  · exact negate arctan Real.arctan_neg 8 8 atan_8_8
  · exact negate arctan Real.arctan_neg 7 7 atan_7_7
  · exact negate arctan Real.arctan_neg 6 6 atan_6_6
  · exact negate arctan Real.arctan_neg 5 5 atan_5_5
  · exact negate arctan Real.arctan_neg 4 4 atan_4_4
  · exact negate arctan Real.arctan_neg 3 3 atan_3_3
  · exact negate arctan Real.arctan_neg 2 2 atan_2_2
  · exact negate arctan Real.arctan_neg 1 1 atan_1_1
  · exact atan_0_0
  · exact atan_1_1
  · exact atan_2_2
  · exact atan_3_3
  · exact atan_4_4
  · exact atan_5_5
  · exact atan_6_6
  · exact atan_7_7
  · exact atan_8_7
  · exact atan_9_8
  · exact atan_10_9
  · exact atan_11_10
  · exact atan_12_10
  · exact atan_13_11
  · exact atan_14_11
  · exact atan_15_12
  · exact atan_16_12

#print axioms atan_grid

-- 3bc737b18c25ff2d004ca39126012c03d4a23f40f6d06dcf7169deb7ae4a2cd1
def asinTable : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 34, 35, 39, 40, 40, 44, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 49, 51, 39, 45, 47, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63]

private theorem asin_0_0 : |(((0 : ℤ):ℝ)/16) - arcsin (((0 : ℤ):ℝ)/16)| ≤ 3/64 := by
  norm_num [Real.arcsin_zero]

private theorem asin_1_1 : |(((1 : ℤ):ℝ)/16) - arcsin (((1 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_2_2 : |(((2 : ℤ):ℝ)/16) - arcsin (((2 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_3_3 : |(((3 : ℤ):ℝ)/16) - arcsin (((3 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_4_4 : |(((4 : ℤ):ℝ)/16) - arcsin (((4 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_5_5 : |(((5 : ℤ):ℝ)/16) - arcsin (((5 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_6_6 : |(((6 : ℤ):ℝ)/16) - arcsin (((6 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_7_7 : |(((7 : ℤ):ℝ)/16) - arcsin (((7 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_8_8 : |(((8 : ℤ):ℝ)/16) - arcsin (((8 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_9_9 : |(((9 : ℤ):ℝ)/16) - arcsin (((9 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_10_11 : |(((11 : ℤ):ℝ)/16) - arcsin (((10 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_11_12 : |(((12 : ℤ):ℝ)/16) - arcsin (((11 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_12_14 : |(((14 : ℤ):ℝ)/16) - arcsin (((12 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_13_15 : |(((15 : ℤ):ℝ)/16) - arcsin (((13 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_14_17 : |(((17 : ℤ):ℝ)/16) - arcsin (((14 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_15_19 : |(((19 : ℤ):ℝ)/16) - arcsin (((15 : ℤ):ℝ)/16)| ≤ 3/64 := by
  apply asinBox <;> norm_num [sl, su, cl, cu, lo, hi]

private theorem asin_16_25 : |(((25 : ℤ):ℝ)/16) - arcsin (((16 : ℤ):ℝ)/16)| ≤ 3/64 := by
  norm_num [Real.arcsin_one]
  exact abs_le.mpr ⟨by linarith [pi_lt_d2], by linarith [pi_gt_d2]⟩

theorem asin_grid : Grid arcsin asinTable := by
  intro u ha hb
  interval_cases u
  · exact negate arcsin Real.arcsin_neg 16 25 asin_16_25
  · exact negate arcsin Real.arcsin_neg 15 19 asin_15_19
  · exact negate arcsin Real.arcsin_neg 14 17 asin_14_17
  · exact negate arcsin Real.arcsin_neg 13 15 asin_13_15
  · exact negate arcsin Real.arcsin_neg 12 14 asin_12_14
  · exact negate arcsin Real.arcsin_neg 11 12 asin_11_12
  · exact negate arcsin Real.arcsin_neg 10 11 asin_10_11
  · exact negate arcsin Real.arcsin_neg 9 9 asin_9_9
  · exact negate arcsin Real.arcsin_neg 8 8 asin_8_8
  · exact negate arcsin Real.arcsin_neg 7 7 asin_7_7
  · exact negate arcsin Real.arcsin_neg 6 6 asin_6_6
  · exact negate arcsin Real.arcsin_neg 5 5 asin_5_5
  · exact negate arcsin Real.arcsin_neg 4 4 asin_4_4
  · exact negate arcsin Real.arcsin_neg 3 3 asin_3_3
  · exact negate arcsin Real.arcsin_neg 2 2 asin_2_2
  · exact negate arcsin Real.arcsin_neg 1 1 asin_1_1
  · exact asin_0_0
  · exact asin_1_1
  · exact asin_2_2
  · exact asin_3_3
  · exact asin_4_4
  · exact asin_5_5
  · exact asin_6_6
  · exact asin_7_7
  · exact asin_8_8
  · exact asin_9_9
  · exact asin_10_11
  · exact asin_11_12
  · exact asin_12_14
  · exact asin_13_15
  · exact asin_14_17
  · exact asin_15_19
  · exact asin_16_25

#print axioms asin_grid

end Enclosures
