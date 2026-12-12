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

theorem checked : changes.all accept = true := by
  simp only [changes,List.all_append,Bool.and_true,
    part0_ok,
    part1_ok,
    part2_ok,
    part3_ok,
    part4_ok,
    part5_ok,
    part6_ok,
    part7_ok,
    part8_ok,
    part9_ok,
    part10_ok,
    part11_ok,
    part12_ok,
    part13_ok,
    part14_ok,
    part15_ok,
    part16_ok,
    part17_ok,
    part18_ok,
    part19_ok,
    part20_ok,
    part21_ok,
    part22_ok,
    part23_ok,
    part24_ok,
    part25_ok,
    part26_ok,
    part27_ok,
    part28_ok,
    part29_ok,
    part30_ok,
    part31_ok,
    part32_ok,
    part33_ok,
    part34_ok,
    part35_ok,
    part36_ok,
    part37_ok,
    part38_ok,
    part39_ok,
    part40_ok,
    part41_ok,
    part42_ok,
    part43_ok,
    part44_ok,
    part45_ok,
    part46_ok,
    part47_ok,
    part48_ok,
    part49_ok,
    part50_ok,
    part51_ok,
    part52_ok,
    part53_ok,
    part54_ok,
    part55_ok,
    part56_ok,
    part57_ok,
    part58_ok,
    part59_ok,
    part60_ok,
    part61_ok,
    part62_ok,
    part63_ok,
    part64_ok,
    part65_ok,
    part66_ok,
    part67_ok,
    part68_ok,
    part69_ok,
    part70_ok,
    part71_ok,
    part72_ok,
    part73_ok,
    part74_ok,
    part75_ok,
    part76_ok,
    part77_ok,
    part78_ok,
    part79_ok,
    part80_ok]

#print axioms checked
end Parity
