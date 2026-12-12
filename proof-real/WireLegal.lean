import WireLogic

/-! Labels cannot alias within a gate and cannot escape the initial layout. -/
namespace Wires
open QForge
set_option maxHeartbeats 1500000

def keys (a : Bag) := a.map Prod.fst

theorem keys_add (a b : Bag) : keys (a+b) = keys a + keys b := Multiset.map_add _ _ _
theorem keys_bit (i : ℕ) (u : Bool) : keys (bit i u) = {i} := rfl

theorem Flow.dom {p : Code} {a b : Bag} {e : Bool} (h : Flow p a b e) :
    keys a = keys b := by
  induction h with
  | seq _ _ ih jh => exact ih.trans jh
  | frame _ _ ih => rw [keys_add,keys_add,ih]
  | _ => rfl

theorem Flow.legal {p : Code} {a b : Bag} {e : Bool} {n : ℕ} (h : Flow p a b e)
    (hd : (keys a).Nodup) (hb : ∀ j ∈ keys a, j < n) :
    p.all (Gate.legal n) = true := by
  induction h with
  | skip => rfl
  | seq f _ ih jh =>
    rw [List.all_append, ih hd hb, jh (f.dom ▸ hd) (by rw [← f.dom]; exact hb)]
    rfl
  | frame _ s ih =>
    rw [keys_add] at hd hb
    exact ih (Multiset.nodup_of_le (Multiset.le_add_right _ _) hd)
      (fun j hj => hb j (Multiset.mem_add.mpr (.inl hj)))
  | _ =>
    simp [keys_add,keys_bit, Multiset.singleton_add, Multiset.nodup_cons, Gate.legal] at hd hb ⊢
    all_goals grind

#print axioms Flow.legal
end Wires
