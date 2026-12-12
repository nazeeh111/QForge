import WireCharges
import WireRows

/-! Bind the macro-level non-Clifford and measurement counts to the
same program as the coherent oracle theorem. Expanded operation counts,
depth and classical feedforward are recomputed from OpenQASM separately. -/
namespace WideAtan
open QForge

theorem total_cost : price circuit = (16472,2132) := by
  obtain ⟨m,n,p,q,a,g⟩ := arithmetic_cost
  simp only [circuit,positive,price_join,table_cost,m,n,p,q,a,g]
  rfl

theorem project_price (p : List Gate) (t m : ℕ) (h : price p = (t,m)) :
    (p.map Gate.ts).sum = t ∧ (p.map Gate.measures).sum = m :=
  Prod.mk.inj h

theorem resources :
    (circuit.map Gate.ts).sum = 16472 ∧ (circuit.map Gate.measures).sum = 2132 :=
  project_price circuit 16472 2132 total_cost

#print axioms resources
end WideAtan
