import ParityCircuit

/-!
Soundness of the packed equivalence test. Only the algorithm below is
run on the concrete circuits. Unpacking an unknown quadratic function is
a proof device used after a successful comparison.
-/
namespace Parity
set_option maxHeartbeats 2000000

/-- Structural recursion keeps the complete phase comparison reducible
in the kernel. The proof needs only permutation, never sortedness. -/
def insertMask (v : Nat) : List Nat → List Nat
  | [] => [v]
  | a :: rest => if v ≤ a then v :: a :: rest else a :: insertMask v rest

def ordered : List Nat → List Nat
  | [] => []
  | a :: rest => insertMask a (ordered rest)

theorem insert_perm (v : Nat) (vs : List Nat) : (insertMask v vs).Perm (v :: vs) := by
  induction vs with
  | nil => exact List.Perm.refl _
  | cons a rest ih =>
    rw [insertMask]
    split
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap _ _ _)

theorem ordered_perm (xs : List Nat) : (ordered xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a xs ih => exact (insert_perm a (ordered xs)).trans (ih.cons a)

def samePhases (a b : List Nat) : Bool := ordered a == ordered b

def outMask : Gate → Nat
  | .x i | .cx _ i => 2^i.val
  | _ => 0

def touched : List Gate → Nat
  | [] => 0
  | g::gs => outMask g ||| touched gs

theorem untouched (gs : List Gate) (i : Wire) (h : (touched gs).testBit i = false)
    (s : Store Nat) : (gs.foldl (step parallel) s).bit i = s.bit i := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [touched,Nat.testBit_or,Bool.or_eq_false_iff] at h
    rw [List.foldl_cons,ih h.2]
    have hg := h.1
    cases g <;> try rfl
    all_goals
      simp only [outMask,Nat.testBit_two_pow,decide_eq_false_iff_not] at hg
      simp only [step,put,if_neg (show i ≠ _ from fun e => hg (congrArg Fin.val e.symm))]

def same (mask : Nat) (s t : Store Nat) : Bool :=
  ((List.finRange 100).all fun i => !(mask.testBit i) || s.bit i == t.bit i) &&
    s.sign == t.sign && samePhases s.pos t.pos && samePhases s.neg t.neg

def check (f g : List Gate) := same (touched f ||| touched g) (packed f) (packed g)

noncomputable def readForm (v : Nat) : Form := by
  classical
  exact if h : ∃ f, Rep f v then Classical.choose h else fun _ => false

theorem readForm_eq {f : Form} {v : Nat} (h : Rep f v) : readForm v = f := by
  have ex : ∃ f, Rep f v := ⟨f,h⟩
  rw [readForm,dif_pos ex]
  have hg := Classical.choose_spec ex
  exact recover hg.1 h.1 hg.2 h.2 rfl

theorem readList {fs : List Form} {xs : List Nat} (h : Related Rep fs xs) :
    xs.map readForm = fs := by
  induction h with
  | nil => rfl
  | cons rel _ ih => rw [List.map_cons,readForm_eq rel,ih]

theorem decoded (gs : List Gate) (x : Point) :
    map (fun v => readForm v x) (packed gs) = simulation x gs := by
  have h := corresponds gs
  have e : map readForm (packed gs) = expressions gs := by
    have hb : (fun i => readForm ((packed gs).bit i)) = (expressions gs).bit := by
      funext i
      exact readForm_eq ⟨(h.affine i).quad,h.bits i⟩
    rw [map,hb,readForm_eq h.sign,readList h.pos,readList h.neg]
  rw [← at_simulation, ← e]
  simp only [map,List.map_map]
  rfl

theorem phase_perm {a b : List Nat} (h : samePhases a b = true) : a.Perm b := by
  have eq : ordered a = ordered b := eq_of_beq h
  have ha := ordered_perm a
  rw [eq] at ha
  exact ha.symm.trans (ordered_perm b)

structure Match (s t : Store Bool) : Prop where
  bits : s.bit = t.bit
  sign : s.sign = t.sign
  pos : s.pos.Perm t.pos
  neg : s.neg.Perm t.neg

theorem equivalent {f g : List Gate} (h : check f g = true) (x : Point) :
    Match (simulation x f) (simulation x g) := by
  rw [← decoded,← decoded]
  simp only [check,same,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hb,hs⟩,hp⟩,hn⟩ := h
  let read := fun v => readForm v x
  have e : (packed f).bit = (packed g).bit := by
    funext i
    have hi := hb i (List.mem_finRange i)
    rw [Bool.or_eq_true] at hi
    rcases hi with hh|hh
    · rw [Bool.not_eq_true',Nat.testBit_or,Bool.or_eq_false_iff] at hh
      unfold packed
      rw [untouched f i hh.1,untouched g i hh.2]
    · exact eq_of_beq hh
  exact ⟨congrArg (fun q : Wire → Nat => fun i => read (q i)) e,
    congrArg read hs,(phase_perm hp).map read,(phase_perm hn).map read⟩

#print axioms equivalent
end Parity
