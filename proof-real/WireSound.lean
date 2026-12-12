import WireLogic

/-!
A derivation in the wire calculus implies exact evaluation of the list
of QForge gates for every assignment of untouched wires. No global
hypothesis that the intermediate phase vanishes is used.
-/
namespace Wires
open QForge

def Fits (s : Bag) (q : ℕ → Bool) :=
  (s.map Prod.fst).Nodup ∧ ∀ v ∈ s, q v.1 = v.2

variable {s a b : Bag} {i : ℕ} {u e : Bool} {q : ℕ → Bool} {p : Code}

theorem Fits.head (h : Fits (bit i u + s) q) : q i = u :=
  h.2 (i,u) (by simp [bit])

theorem Fits.tail (h : Fits (bit i u + s) q) : Fits s q := by
  have hd := h.1
  simp only [bit, Multiset.singleton_add, Multiset.map_cons,
    Multiset.nodup_cons] at hd
  exact ⟨hd.2, fun v hv => h.2 v (Multiset.mem_add.mpr (.inr hv))⟩

theorem Fits.write (h : Fits (bit i u + s) q) (w : Bool) :
    Fits (bit i w + s) (put q i w) := by
  have hd := h.1
  simp only [bit, Multiset.singleton_add, Multiset.map_cons,
    Multiset.nodup_cons] at hd
  refine ⟨by simpa only [bit, Multiset.singleton_add, Multiset.map_cons,
    Multiset.nodup_cons] using hd, ?_⟩
  intro v hv
  rcases Multiset.mem_add.mp hv with h' | h'
  · have hv' : v = (i,w) := Multiset.mem_singleton.mp h'
    subst v
    simp [put]
  · have ne : v.1 ≠ i := fun eq =>
      hd.1 (Multiset.mem_map.mpr ⟨v,h',eq⟩)
    simp only [put, if_neg ne]
    exact h.tail.2 v h'

def Executes (p : Code) (a b : Bag) (e : Bool) :=
  ∀ (s : Bag) (q : ℕ → Bool) (t : Bool), Fits (a+s) q →
    ∃ q', run scalar p ⟨q,t,false⟩ = ⟨q',t ^^ e,false⟩ ∧ Fits (b+s) q'

theorem Flow.sound (h : Flow p a b e) : Executes p a b e := by
  induction h with
  | skip d => intro s q t hin; exact ⟨q,by simp [run],hin⟩
  | seq _ _ ih jh =>
    intro s q t hin
    obtain ⟨q',hp,h'⟩ := ih s q t hin
    obtain ⟨q'',hq,h''⟩ := jh s q' _ h'
    refine ⟨q'',?_,h''⟩
    unfold run at *
    rw [List.foldl_append, hp, hq, Bool.xor_assoc]
  | frame _ r ih =>
    intro s q t hin
    rw [add_assoc] at hin
    rw [add_assoc]
    exact ih (r+s) q t hin
  | x i u =>
    intro s q t hin
    refine ⟨_,?_,hin.write (!u)⟩
    simp [run, step, scalar, hin.head]
  | cx i j u v =>
    intro s q t hin
    simp only [add_assoc] at hin ⊢
    refine ⟨_,?_,hin.write (v ^^ u)⟩
    simp [run, step, scalar, hin.head, hin.tail.head]
  | r0 i j k u v w =>
    intro s q t hin
    simp only [add_assoc] at hin ⊢
    refine ⟨_,?_,hin.write (w ^^ (u && v))⟩
    simp [run, step, scalar, hin.head, hin.tail.head, hin.tail.tail.head]
  | r1 i j k u v w =>
    intro s q t hin
    simp only [add_assoc] at hin ⊢
    refine ⟨_,?_,hin.write (w ^^ (u && v))⟩
    simp [run, step, scalar, hin.head, hin.tail.head, hin.tail.tail.head]
  | make i j k u v =>
    intro s q t hin
    simp only [add_assoc] at hin ⊢
    refine ⟨_,?_,hin.write (u && v)⟩
    simp [run, step, scalar, hin.head, hin.tail.head, hin.tail.tail.head]
  | erase i j k u v =>
    intro s q t hin
    simp only [add_assoc] at hin ⊢
    refine ⟨_,?_,hin.write false⟩
    simp [run, step, scalar, hin.head, hin.tail.head, hin.tail.tail.head]

theorem Flow.closed (h : Flow p a b false) (hin : Fits a q) :
    ∃ q', run scalar p ⟨q,false,false⟩ = ⟨q',false,false⟩ ∧ Fits b q' := by
  simpa using h.sound 0 q false (by simpa using hin)

#print axioms Flow.sound
end Wires
