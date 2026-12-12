import QForge.Semantics

-- Recreate with python -m qforge.lean. The independent binder checks the full file.
-- Specification SHA256 0b42dee2d7d3300ccad3ab30a2bb0735761740f0fc9757b57f9b5dca3fee4c97
-- Circuit SHA256 0eb0386dde69b8f7421156c3d98d3ef60658abff9da71a14647cb2db1de6bb4e
-- OpenQASM SHA256 3c8cad2b541870b39c17e86ad5afc7a525f2d973239cb0e2ac4a44b3ba94e020
namespace QForge.Checked_0eb0386dde69b8f74211
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def circuit : List Gate := [
  .cx 6 0,
  .cx 6 12,
  .r0 0 12 6,
  .cx 7 1,
  .cx 7 6,
  .r0 1 6 7,
  .cx 8 2,
  .cx 8 7,
  .r0 2 7 8,
  .cx 9 3,
  .cx 9 8,
  .r0 3 8 9,
  .cx 10 4,
  .cx 10 9,
  .r0 4 9 10,
  .cx 10 5,
  .r1 4 9 10,
  .cx 10 9,
  .cx 9 4,
  .r1 3 8 9,
  .cx 9 8,
  .cx 8 3,
  .r1 2 7 8,
  .cx 8 7,
  .cx 7 2,
  .r1 1 6 7,
  .cx 7 6,
  .cx 6 1,
  .r1 0 12 6,
  .cx 6 12,
  .cx 12 0,
  .cx 11 5,
  .cx 9 12,
  .cx 9 13,
  .cx 9 14,
  .cx 9 15,
  .cx 9 16,
  .cx 9 5,
  .r0 9 8 17,
  .cx 17 12,
  .cx 12 13,
  .r0 17 7 12,
  .cx 12 13,
  .r1 9 8 17,
  .cx 10 14,
  .cx 10 15,
  .cx 10 16,
  .cx 10 5,
  .r0 11 10 17,
  .cx 17 12,
  .cx 17 13,
  .cx 17 14,
  .cx 17 15,
  .cx 17 16,
  .cx 17 5,
  .r0 17 7 12,
  .r0 17 8 18,
  .cx 18 12,
  .r0 18 7 13,
  .r1 17 8 18,
  .r0 17 9 18,
  .cx 18 14,
  .cx 18 15,
  .cx 18 16,
  .cx 18 5,
  .r0 18 7 12,
  .r0 18 8 19,
  .r0 19 7 12,
  .r1 18 8 19,
  .r1 17 9 18,
  .r1 11 10 17,
  .cx 12 0,
  .cx 12 17,
  .r0 0 17 12,
  .cx 13 1,
  .cx 13 12,
  .r0 1 12 13,
  .cx 14 2,
  .cx 14 13,
  .r0 2 13 14,
  .cx 15 3,
  .cx 15 14,
  .r0 3 14 15,
  .cx 16 4,
  .cx 16 15,
  .r0 4 15 16,
  .cx 16 5,
  .r1 4 15 16,
  .cx 16 15,
  .cx 15 4,
  .r1 3 14 15,
  .cx 15 14,
  .cx 14 3,
  .r1 2 13 14,
  .cx 14 13,
  .cx 13 2,
  .r1 1 12 13,
  .cx 13 12,
  .cx 12 1,
  .r1 0 17 12,
  .cx 12 17,
  .cx 17 0,
  .r0 11 10 17,
  .r0 17 9 18,
  .r0 18 8 19,
  .r1 19 7 12,
  .r1 18 8 19,
  .r1 18 7 12,
  .cx 18 16,
  .cx 18 15,
  .cx 18 14,
  .r1 17 9 18,
  .r0 17 8 18,
  .r1 18 7 13,
  .cx 18 12,
  .r1 17 8 18,
  .r1 17 7 12,
  .cx 17 16,
  .cx 17 15,
  .cx 17 14,
  .cx 17 13,
  .cx 17 12,
  .r1 11 10 17,
  .cx 10 16,
  .cx 10 15,
  .cx 10 14,
  .r0 9 8 17,
  .cx 12 13,
  .r1 17 7 12,
  .cx 12 13,
  .cx 17 12,
  .r1 9 8 17,
  .cx 9 16,
  .cx 9 15,
  .cx 9 14,
  .cx 9 13,
  .cx 9 12]

def table : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 14, 15, 16, 17, 18, 19, 27, 28, 29, 30, 30, 31, 31, 32, 32, 33, 34, 35, 36, 37, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 51, 52, 52, 53, 54, 55, 55, 56, 56, 57, 58, 59, 60, 61, 62, 63]

theorem checked : verify 6 20 circuit table = true := by decide +kernel

theorem correct : Implements 6 20 circuit table := sound checked

theorem resources :
    (circuit.map Gate.ts).sum = 200 ∧ (circuit.map Gate.measures).sum = 0 ∧
    20 ≤ 2*6 + 10 := by decide +kernel

theorem superposition {A : Type} [Zero A] [Neg A] [Add A]
    (ψ : Pair 6 → A) (inputs : List (Pair 6)) (dst : Nat → Bool) :
    amplitude 20 (fun p => run scalar circuit (basis 6 p.1.val p.2.val)) ψ inputs dst =
    amplitude 20 (fun p => basis 6 p.1.val ((p.2.val + table.getD p.1.val 0) % 2^6))
      ψ inputs dst := coherent correct ψ inputs dst

#print axioms correct
#print axioms superposition
#print axioms resources
end QForge.Checked_0eb0386dde69b8f74211
