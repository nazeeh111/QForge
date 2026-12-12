import PrimitiveLift

/-!
Lower to a single instruction stream, with physical rather than local
indices. On every permitted input column, executing the expansion as
a complex vector transformation agrees with the signed execution.
-/
namespace Physical
open QForge Branch LocalGates
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def relocate (a b t : ℕ) (g : Op) : Op :=
  let f := fun i => if i=0 then a else if i=1 then b else t
  match g with
  | .x x => .x (f x)
  | .cx x y => .cx (f x) (f y)
  | .phase x k => .phase (f x) k
  | .h x => .h (f x)

def unitary (a b t : ℕ) (m : Macro) : List Instr :=
  ((gates m).map (relocate a b t)).map Instr.gate

def expand : Gate → List Instr
  | .x t => [.gate (.x t)]
  | .cx a t => [.gate (.cx a t)]
  | .ccx a b t => unitary a b t .ccx
  | .r0 a b t => unitary a b t .r0
  | .r1 a b t => unitary a b t .r1
  | .make a b t => unitary a b t .make
  | .erase a b t => [.gate (.h t),.measure t,.ifCZ a b,.ifX t]

def primitives (code : List Gate) := code.flatMap expand

theorem unitary_prefix (ls : List Op) (rest : List Instr) (ψ : Wave) (r : Bits) (m : Bool) :
    execute (ls.map Instr.gate ++ rest) r m ψ =
      execute rest r m (ls.foldl applyOp ψ) := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,List.cons_append,execute,ih,List.foldl_cons]

theorem three_prefix {n a b t : ℕ} {q u : Bits} {gain : ℂ} (kind : Macro)
    (h : three kind a b t q u gain)
    (hl : a < n ∧ b < n ∧ t < n ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t)
    (rest : List Instr) (z : ℂ) (r : Bits) (m : Bool) :
    execute (unitary a b t kind ++ rest) r m (ket q z) =
      execute rest r m (ket u (z * gain)) := by
  let p : Ports := ⟨a,b,t,hl.2.2.2.1,hl.2.2.2.2.1,hl.2.2.2.2.2⟩
  have eq : relocate a b t = p.rename := by
    funext g
    cases g <;> rfl
  rw [unitary,unitary_prefix,eq,p.lift_three kind q u z gain h]

/-- The last measurement bit need not be initialized. No lowered gate
uses the old bit before overwriting it with a new measurement. -/
theorem block_step {n : ℕ} {g : Gate} {q u : Bits} {gain : ℂ} (r : Bits)
    (h : Column q u (r 0) gain g) (hl : g.legal n = true)
    (rest : List Instr) (m : Bool) (z : ℂ) :
    ∃ last, execute (expand g ++ rest) r m (ket q z) =
      execute rest (fun i => r (i + g.measures)) last (ket u (z * gain)) := by
  cases g with
  | x t =>
    obtain ⟨eq,raw⟩ := h
    have e := raw (code (!(q t))) (by cases q t <;> decide)
    rw [if_pos rfl] at e
    have eg : gain = 1 := e.symm.trans (by
      have e₁ := (x_rule (q t)).exact (code (!(q t))) (by cases q t <;> decide)
      rw [if_pos rfl] at e₁
      exact e₁)
    subst u
    refine ⟨m, ?_⟩
    rw [eg,mul_one,expand,List.cons_append,List.nil_append,execute,ket_x]
    rfl
  | cx x t =>
    obtain ⟨eq,raw⟩ := h
    have e := raw (pair (q x) (q t ^^ q x)) (by cases q x <;> cases q t <;> decide)
    rw [if_pos rfl] at e
    have eg : gain = 1 := e.symm.trans (by
      have e₁ := (cx_rule (q x) (q t)).exact (pair (q x) (q t ^^ q x))
        (by cases q x <;> cases q t <;> decide)
      rw [if_pos rfl] at e₁
      exact e₁)
    have ne : x ≠ t := by
      simp [Gate.legal] at hl
      exact hl.2
    subst u
    refine ⟨m, ?_⟩
    rw [eg,mul_one,expand,List.cons_append,List.nil_append,execute,ket_cx q z x t ne]
    rfl
  | ccx a b t =>
    refine ⟨m, three_prefix (n:=n) .ccx h ?_ rest z r m⟩
    simpa [Gate.legal,and_assoc] using hl
  | r0 a b t =>
    refine ⟨m, three_prefix (n:=n) .r0 h ?_ rest z r m⟩
    simpa [Gate.legal,and_assoc] using hl
  | r1 a b t =>
    refine ⟨m, three_prefix (n:=n) .r1 h ?_ rest z r m⟩
    simpa [Gate.legal,and_assoc] using hl
  | make a b t =>
    change q t = false ∧ three .make a b t q u gain at h
    refine ⟨m, three_prefix (n:=n) .make h.2 ?_ rest z r m⟩
    simpa [Gate.legal,and_assoc] using hl
  | erase a b t =>
    have legal : a < n ∧ b < n ∧ t < n ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t := by
      simpa [Gate.legal,and_assoc] using hl
    obtain ⟨ht,hu,hg⟩ := h
    rw [ht] at hg
    have eg : gain = 1/hden := hg.symm.trans (LocalGates.erase _ _).1
    rw [Bool.xor_self] at hu
    subst u
    refine ⟨r 0, ?_⟩
    simp only [expand,List.cons_append,List.nil_append,execute,eg,Gate.measures,
      erase_step q z (r 0) a b t legal.2.2.2.2.1 legal.2.2.2.2.2 ht]

theorem column {gs : List Gate} {q u r : Bits} {a : ℂ} {n : ℕ}
    (h : Evolves gs q u r a) (hl : gs.all (Gate.legal n) = true)
    (m : Bool) (z : ℂ) :
    execute (primitives gs) r m (ket q z) = ket u (z*a) := by
  induction h generalizing m z with
  | empty q r => rw [mul_one]; rfl
  | @gate g gs q t u r a b first tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at hl
    obtain ⟨last,eq⟩ := block_step r first hl.1 (primitives gs) m z
    change execute (expand g ++ primitives gs) r m (ket q z) = _
    rw [eq,ih hl.2 last (z*a),mul_assoc]

#print axioms column
end Physical
