import QuantumComputationDiscoveries.Primitives.Arcsin

open QuantumComputation QuantumComputation.Specs QuantumComputation.Specs.ArcsinImpl

-- Check the actual answers as well as the challenge's existential statement.
example : arcsinK25ConstCost = 369800 := rfl
example : arcsinAncillas .k25 = 50 := by
  classical
  exact ite_eq_left (show isBenchRegime ArcsinPrec.k25.k ArcsinPrec.k25.eps from ⟨rfl, le_rfl⟩)
example : (fullK25Ops.map Op102.tCount).sum = 3698 := tCount_fullK25Ops
example : (fullK25Ops.map Op102.andCount).sum = 776 := andCount_fullK25Ops
example : ∀ y ∈ arcsinValidInputs 25, SatisfiesArcsinAbsError 1.25e-7 y (z25 y) :=
  z25_satisfies_abs_error

#check arcsin_correctness
#check arcsin_k25_const_cost
#check exec_fullK25Ops
#print axioms arcsin_correctness
#print axioms arcsin_k25_const_cost
#print axioms exec_fullK25Ops
#print axioms z25_satisfies_abs_error
#print axioms tCount_fullK25Ops
#print axioms count_TOFF_k25DynCircuit
#print axioms arcsinAncillas
#print axioms arcsinProgram
#print axioms arcsinK25ConstCost
