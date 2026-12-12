import WireRegisters
import WireSound

/-! The layout assertions are equivalent to the external little-endian
register convention on precisely the 100 wires of the circuit. -/
namespace WideAtan
open QForge Wires
set_option maxHeartbeats 1500000

def initial (x b : ℤ) := reg acc b + reg data x + reg aux 0
def enc (x : ℤ) := (x % 33554432).toNat

theorem reg_indices (l : List ℕ) (x : ℤ) :
    (reg l x).map Prod.fst = (l : Multiset ℕ) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [reg_cons, Multiset.map_add, ih, bit, Multiset.map_singleton, Multiset.singleton_add]
    rfl

theorem initial_distinct (x b : ℤ) : ((initial x b).map Prod.fst).Nodup := by
  simp only [initial, Multiset.map_add, reg_indices, Multiset.coe_add]
  change (acc ++ data ++ aux).Nodup
  decide +kernel

def Agrees (q : ℕ → Bool) (s : Bag) := ∀ v ∈ s, q v.1 = v.2

theorem agrees_add (q : ℕ → Bool) (s t : Bag) :
    Agrees q (s+t) ↔ Agrees q s ∧ Agrees q t := by
  simp only [Agrees, Multiset.mem_add]
  constructor
  · exact fun h => ⟨fun v hv => h v (.inl hv),fun v hv => h v (.inr hv)⟩
  · rintro ⟨h,k⟩ v (hv|hv)
    · exact h v hv
    · exact k v hv

theorem agree_range (q : ℕ → Bool) (i n x : ℕ) :
    Agrees q (reg (List.range' i n) x) ↔ ∀ j < n, q (i+j) = x.testBit j := by
  induction n generalizing i x with
  | zero => simp [Agrees]
  | succ n ih =>
    have hl : low x = x.testBit 0 := by
      rw [Nat.testBit_zero,low]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    have hd : (x:ℤ)/2 = ((x/2:ℕ):ℤ) := by omega
    have he : Agrees q (bit i (low x)) ↔ q i = x.testBit 0 := by
      rw [hl]
      simp [Agrees,bit]
    rw [List.range'_succ, reg_cons, agrees_add, he, hd, ih]
    constructor
    · rintro ⟨h,k⟩ (_|j) hj
      · exact h
      · rw [Nat.testBit_succ,show i+j.succ=i+1+j by omega]
        exact k j (by omega)
    · intro h
      refine ⟨h 0 (by omega),?_⟩
      intro j hj
      rw [← Nat.testBit_succ, show i+1+j=i+j.succ by omega]
      exact h j.succ (by omega)

theorem enc_reg (l : List ℕ) (x : ℤ) (h : l.length = 25) : reg l x = reg l (enc x) := by
  have he : (enc x:ℤ) = x%33554432 := by unfold enc; omega
  rw [he, show (33554432:ℤ) = 2^l.length by rw [h]; decide, reg_mod]

theorem initial_fits (q : ℕ → Bool) (x b : ℤ) :
    Fits (initial x b) q ↔ ∀ j < 100, q j = word 25 (enc x) (enc b) j := by
  change ((initial x b).map Prod.fst).Nodup ∧ Agrees q (initial x b) ↔ _
  rw [and_iff_right (initial_distinct x b)]
  unfold initial
  rw [enc_reg acc b (by decide),enc_reg data x (by decide),agrees_add,agrees_add]
  unfold acc data aux
  rw [List.range_eq_range',agree_range,agree_range]
  have h0 := agree_range q 50 50 0
  rw [Int.natCast_zero] at h0
  rw [h0]
  constructor
  · rintro ⟨⟨hb,hx⟩,ha⟩ j hj
    unfold word
    split
    · rename_i h
      simpa using hb j h
    · split
      · convert hx (j-25) (by omega) using 2
        omega
      · have v := ha (j-50) (by omega)
        rw [show 50+(j-50)=j by omega] at v
        simpa using v
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j hj
      simpa [word,hj] using h j (by omega)
    · intro j hj
      simpa [word,show ¬25+j<25 by omega,show 25+j<2*25 by omega] using h (25+j) (by omega)
    · intro j hj
      simpa [word,show ¬50+j<25 by omega,show ¬50+j<2*25 by omega] using h (50+j) (by omega)

theorem execute {p : Code} {x b y : ℤ} (h : Flow p (initial x b) (initial x y) false) :
    Valid 100 (run scalar p (basis 25 (enc x) (enc b))) (word 25 (enc x) (enc y)) := by
  have hs : Fits (initial x b) (word 25 (enc x) (enc b)) :=
    (initial_fits _ _ _).mpr (fun _ _ => rfl)
  obtain ⟨q,eq,hq⟩ := h.closed hs
  rw [basis, eq]
  exact ⟨rfl,rfl,(initial_fits _ _ _).mp hq⟩

#print axioms execute
end WideAtan
