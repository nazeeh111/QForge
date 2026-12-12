import ParityData

/-! Independent reductions on the literal instruction lists. -/
namespace Parity
set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem part0_ok : part0.all accept = true := by decide +kernel
theorem part1_ok : part1.all accept = true := by decide +kernel
theorem part2_ok : part2.all accept = true := by decide +kernel
theorem part3_ok : part3.all accept = true := by decide +kernel
theorem part4_ok : part4.all accept = true := by decide +kernel
theorem part5_ok : part5.all accept = true := by decide +kernel
theorem part6_ok : part6.all accept = true := by decide +kernel
theorem part7_ok : part7.all accept = true := by decide +kernel
theorem part8_ok : part8.all accept = true := by decide +kernel
theorem part9_ok : part9.all accept = true := by decide +kernel
theorem part10_ok : part10.all accept = true := by decide +kernel
theorem part11_ok : part11.all accept = true := by decide +kernel
theorem part12_ok : part12.all accept = true := by decide +kernel
theorem part13_ok : part13.all accept = true := by decide +kernel
theorem part14_ok : part14.all accept = true := by decide +kernel
theorem part15_ok : part15.all accept = true := by decide +kernel
theorem part16_ok : part16.all accept = true := by decide +kernel
theorem part17_ok : part17.all accept = true := by decide +kernel
theorem part18_ok : part18.all accept = true := by decide +kernel
theorem part19_ok : part19.all accept = true := by decide +kernel
theorem part20_ok : part20.all accept = true := by decide +kernel
theorem part21_ok : part21.all accept = true := by decide +kernel
theorem part22_ok : part22.all accept = true := by decide +kernel
theorem part23_ok : part23.all accept = true := by decide +kernel
theorem part24_ok : part24.all accept = true := by decide +kernel
theorem part25_ok : part25.all accept = true := by decide +kernel
theorem part26_ok : part26.all accept = true := by decide +kernel
theorem part27_ok : part27.all accept = true := by decide +kernel
theorem part28_ok : part28.all accept = true := by decide +kernel
theorem part29_ok : part29.all accept = true := by decide +kernel
theorem part30_ok : part30.all accept = true := by decide +kernel
theorem part31_ok : part31.all accept = true := by decide +kernel
theorem part32_ok : part32.all accept = true := by decide +kernel
theorem part33_ok : part33.all accept = true := by decide +kernel
theorem part34_ok : part34.all accept = true := by decide +kernel
theorem part35_ok : part35.all accept = true := by decide +kernel
theorem part36_ok : part36.all accept = true := by decide +kernel
theorem part37_ok : part37.all accept = true := by decide +kernel
theorem part38_ok : part38.all accept = true := by decide +kernel
theorem part39_ok : part39.all accept = true := by decide +kernel
theorem part40_ok : part40.all accept = true := by decide +kernel
theorem part41_ok : part41.all accept = true := by decide +kernel
theorem part42_ok : part42.all accept = true := by decide +kernel
theorem part43_ok : part43.all accept = true := by decide +kernel
theorem part44_ok : part44.all accept = true := by decide +kernel
theorem part45_ok : part45.all accept = true := by decide +kernel
theorem part46_ok : part46.all accept = true := by decide +kernel
theorem part47_ok : part47.all accept = true := by decide +kernel
theorem part48_ok : part48.all accept = true := by decide +kernel
theorem part49_ok : part49.all accept = true := by decide +kernel
theorem part50_ok : part50.all accept = true := by decide +kernel
theorem part51_ok : part51.all accept = true := by decide +kernel
theorem part52_ok : part52.all accept = true := by decide +kernel
theorem part53_ok : part53.all accept = true := by decide +kernel
theorem part54_ok : part54.all accept = true := by decide +kernel
theorem part55_ok : part55.all accept = true := by decide +kernel
theorem part56_ok : part56.all accept = true := by decide +kernel
theorem part57_ok : part57.all accept = true := by decide +kernel
theorem part58_ok : part58.all accept = true := by decide +kernel
theorem part59_ok : part59.all accept = true := by decide +kernel
theorem part60_ok : part60.all accept = true := by decide +kernel
theorem part61_ok : part61.all accept = true := by decide +kernel
theorem part62_ok : part62.all accept = true := by decide +kernel
theorem part63_ok : part63.all accept = true := by decide +kernel
theorem part64_ok : part64.all accept = true := by decide +kernel
theorem part65_ok : part65.all accept = true := by decide +kernel
theorem part66_ok : part66.all accept = true := by decide +kernel
theorem part67_ok : part67.all accept = true := by decide +kernel
theorem part68_ok : part68.all accept = true := by decide +kernel
theorem part69_ok : part69.all accept = true := by decide +kernel
theorem part70_ok : part70.all accept = true := by decide +kernel
theorem part71_ok : part71.all accept = true := by decide +kernel
theorem part72_ok : part72.all accept = true := by decide +kernel
theorem part73_ok : part73.all accept = true := by decide +kernel
theorem part74_ok : part74.all accept = true := by decide +kernel
theorem part75_ok : part75.all accept = true := by decide +kernel
theorem part76_ok : part76.all accept = true := by decide +kernel
theorem part77_ok : part77.all accept = true := by decide +kernel
theorem part78_ok : part78.all accept = true := by decide +kernel
theorem part79_ok : part79.all accept = true := by decide +kernel
theorem part80_ok : part80.all accept = true := by decide +kernel

theorem accepted_append {a b : List Item} (ha : a.all accept = true)
    (hb : b.all accept = true) : (a ++ b).all accept = true := by
  rw [List.all_append,ha,hb]
  rfl

set_option maxHeartbeats 3000000

theorem checked : changes.all accept = true := by
  have h :=
    accepted_append part0_ok <|
    accepted_append part1_ok <|
    accepted_append part2_ok <|
    accepted_append part3_ok <|
    accepted_append part4_ok <|
    accepted_append part5_ok <|
    accepted_append part6_ok <|
    accepted_append part7_ok <|
    accepted_append part8_ok <|
    accepted_append part9_ok <|
    accepted_append part10_ok <|
    accepted_append part11_ok <|
    accepted_append part12_ok <|
    accepted_append part13_ok <|
    accepted_append part14_ok <|
    accepted_append part15_ok <|
    accepted_append part16_ok <|
    accepted_append part17_ok <|
    accepted_append part18_ok <|
    accepted_append part19_ok <|
    accepted_append part20_ok <|
    accepted_append part21_ok <|
    accepted_append part22_ok <|
    accepted_append part23_ok <|
    accepted_append part24_ok <|
    accepted_append part25_ok <|
    accepted_append part26_ok <|
    accepted_append part27_ok <|
    accepted_append part28_ok <|
    accepted_append part29_ok <|
    accepted_append part30_ok <|
    accepted_append part31_ok <|
    accepted_append part32_ok <|
    accepted_append part33_ok <|
    accepted_append part34_ok <|
    accepted_append part35_ok <|
    accepted_append part36_ok <|
    accepted_append part37_ok <|
    accepted_append part38_ok <|
    accepted_append part39_ok <|
    accepted_append part40_ok <|
    accepted_append part41_ok <|
    accepted_append part42_ok <|
    accepted_append part43_ok <|
    accepted_append part44_ok <|
    accepted_append part45_ok <|
    accepted_append part46_ok <|
    accepted_append part47_ok <|
    accepted_append part48_ok <|
    accepted_append part49_ok <|
    accepted_append part50_ok <|
    accepted_append part51_ok <|
    accepted_append part52_ok <|
    accepted_append part53_ok <|
    accepted_append part54_ok <|
    accepted_append part55_ok <|
    accepted_append part56_ok <|
    accepted_append part57_ok <|
    accepted_append part58_ok <|
    accepted_append part59_ok <|
    accepted_append part60_ok <|
    accepted_append part61_ok <|
    accepted_append part62_ok <|
    accepted_append part63_ok <|
    accepted_append part64_ok <|
    accepted_append part65_ok <|
    accepted_append part66_ok <|
    accepted_append part67_ok <|
    accepted_append part68_ok <|
    accepted_append part69_ok <|
    accepted_append part70_ok <|
    accepted_append part71_ok <|
    accepted_append part72_ok <|
    accepted_append part73_ok <|
    accepted_append part74_ok <|
    accepted_append part75_ok <|
    accepted_append part76_ok <|
    accepted_append part77_ok <|
    accepted_append part78_ok <|
    accepted_append part79_ok part80_ok
  exact h

#print axioms checked
end Parity
