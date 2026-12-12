import Std

/-!
A signed monomial semantics. The clean AND and its measurement inverse are
partial operations. The bad flag is sticky. A measured inverse denotes either
normalized branch after feedforward, with a common 1/√2 omitted.
-/
namespace QForge

inductive Gate where
  | x (t : Nat)
  | cx (c t : Nat)
  | ccx (a b t : Nat)
  | r0 (a b t : Nat)
  | r1 (a b t : Nat)
  | make (a b t : Nat)
  | erase (a b t : Nat)
deriving DecidableEq, Repr

def Gate.legal (n : Nat) : Gate → Bool
  | .x t => t < n
  | .cx c t => c < n && t < n && c != t
  | .ccx a b t | .r0 a b t | .r1 a b t | .make a b t | .erase a b t =>
    a < n && b < n && t < n && a != b && a != t && b != t

def Gate.ts : Gate → Nat
  | .ccx .. => 7
  | .r0 .. | .r1 .. | .make .. => 4
  | _ => 0

def Gate.measures : Gate → Nat
  | .erase .. => 1
  | _ => 0

structure State (α : Type) where
  wire : Nat → α
  sign : α
  bad : α

def put {α : Type} (q : Nat → α) (t : Nat) (v : α) : Nat → α :=
  fun i => if i = t then v else q i

structure Logic (α : Type) where
  high : α
  flip : α → α → α
  both : α → α → α
  either : α → α → α

def scalar : Logic Bool := ⟨true, Bool.xor, Bool.and, Bool.or⟩
def packed (m : Nat) : Logic Nat := ⟨2^m-1, Nat.xor, Nat.land, Nat.lor⟩

def step {α : Type} (l : Logic α) (s : State α) (g : Gate) : State α :=
  let q := s.wire
  let change := fun t d => put q t (l.flip (q t) d)
  let prod := fun a b => l.both (q a) (q b)
  match g with
  | .x t => ⟨change t l.high, s.sign, s.bad⟩
  | .cx c t => ⟨change t (q c), s.sign, s.bad⟩
  | .ccx a b t => ⟨change t (prod a b), s.sign, s.bad⟩
  | .r0 a b t =>
    ⟨change t (prod a b), l.flip s.sign (l.both (prod a b) (q t)), s.bad⟩
  | .r1 a b t =>
    ⟨change t (prod a b), l.flip s.sign (l.both (prod a b) (l.flip (q t) l.high)), s.bad⟩
  | .make a b t => ⟨change t (prod a b), s.sign, l.either s.bad (q t)⟩
  | .erase a b t =>
    ⟨change t (prod a b), s.sign, l.either s.bad (l.flip (q t) (prod a b))⟩

def run {α : Type} (l : Logic α) (gs : List Gate) (s : State α) :=
  gs.foldl (step l) s

/-- Normalized X-basis measurement phase, followed by a controlled Z.
For each outcome the two exponents cancel exactly. The reset flips the
measured target precisely when the outcome is one. -/
theorem erase_branch (a b t m : Bool) (h : t = (a && b)) :
    ((t && m) ^^ (m && a && b)) = false ∧ (m ^^ m) = false := by
  subst t
  cases a <;> cases b <;> cases m <;> decide

def readLane (i : Nat) (s : State Nat) : State Bool :=
  ⟨fun j => (s.wire j).testBit i, s.sign.testBit i, s.bad.testBit i⟩

theorem readWrite (i t v : Nat) (q : Nat → Nat) :
    (fun j => (put q t v j).testBit i) = put (fun j => (q j).testBit i) t (v.testBit i) := by
  funext j
  by_cases h : j = t <;> simp [put, h]

theorem readStep {i m : Nat} (hi : i < m) (s : State Nat) (g : Gate) :
    readLane i (step (packed m) s g) = step scalar (readLane i s) g := by
  cases g <;> simp only [readLane, step, packed, scalar, readWrite] <;>
    simp [hi]

theorem readRun {i m : Nat} (hi : i < m) (s : State Nat) (gs : List Gate) :
    readLane i (run (packed m) gs s) = run scalar gs (readLane i s) := by
  unfold run
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons, ih, readStep hi]

/-- A truth vector has one bit for each accumulator value. -/
def tab (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => tab f m ||| (if f m then 2^m else 0)

theorem tab_spec (f : Nat → Bool) (m i : Nat) :
    (tab f m).testBit i = (decide (i < m) && f i) := by
  induction m with
  | zero => simp [tab]
  | succ m ih =>
    rw [tab, Nat.testBit_or, ih]
    by_cases h : i = m
    · subst i
      cases f m <;> simp
    · have neq : m ≠ i := Ne.symm h
      have he : i < m+1 ↔ i < m := by omega
      cases f m <;> simp [neq, he]

/-- Low wires are b, high data wires x. All other wires are clean. -/
def word (k x b j : Nat) : Bool :=
  if j < k then b.testBit j else if j < 2*k then x.testBit (j-k) else false

def basis (k x b : Nat) : State Bool := ⟨word k x b, false, false⟩

def row (k x : Nat) : State Nat :=
  ⟨fun j => tab (fun b => word k x b j) (2^k), 0, 0⟩

theorem row_spec {k x b : Nat} (hb : b < 2^k) : readLane b (row k x) = basis k x b := by
  simp [readLane, row, basis, tab_spec, hb]

def verifyRow (k n x z : Nat) (gs : List Gate) : Bool :=
  let r := run (packed (2^k)) gs (row k x)
  (r.bad == 0 && r.sign == 0) &&
  (List.range n).all fun j => r.wire j == tab (fun b => word k x ((b+z) % 2^k) j) (2^k)

def Valid (n : Nat) (s : State Bool) (target : Nat → Bool) : Prop :=
  s.bad = false ∧ s.sign = false ∧ ∀ j, j < n → s.wire j = target j

theorem row_sound {k n x z : Nat} {gs : List Gate}
    (h : verifyRow k n x z gs = true) (b : Nat) (hb : b < 2^k) :
    Valid n (run scalar gs (basis k x b)) (word k x ((b+z) % 2^k)) := by
  simp only [verifyRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rw [← row_spec hb, ← readRun hb]
  unfold Valid
  refine ⟨?_, ?_, ?_⟩
  · simp [readLane, h.1.1]
  · simp [readLane, h.1.2]
  · intro j hj
    simp [readLane, h.2 j hj, tab_spec, hb]

def verify (k n : Nat) (gs : List Gate) (table : List Nat) : Bool :=
  (2*k ≤ n && gs.all (Gate.legal n) && table.length == 2^k && table.all (· < 2^k)) &&
  (List.range (2^k)).all fun x => verifyRow k n x (table.getD x 0) gs

def Implements (k n : Nat) (gs : List Gate) (table : List Nat) : Prop :=
  2*k ≤ n ∧ (∀ g ∈ gs, g.legal n = true) ∧ table.length = 2^k ∧
  (∀ z ∈ table, z < 2^k) ∧
  ∀ x b : Nat, x < 2^k → b < 2^k →
    Valid n (run scalar gs (basis k x b)) (word k x ((b + table.getD x 0) % 2^k))

theorem sound {k n : Nat} {gs : List Gate} {table : List Nat}
    (h : verify k n gs table = true) : Implements k n gs table := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, fun x b hx hb => row_sound (h.2 x hx) b hb⟩

/-- Linear extension on any finite superposition. A coefficient can itself
be an amplitude vector on an untouched reference register. -/
abbrev Pair (k : Nat) := Fin (2^k) × Fin (2^k)

def amplitude {k : Nat} {A : Type} [Zero A] [Neg A] [Add A]
    (n : Nat) (cols : Pair k → State Bool) (ψ : Pair k → A)
    (inputs : List (Pair k)) (dst : Nat → Bool) : A :=
  (inputs.map fun p =>
    let s := cols p
    if !s.bad && (List.range n).all (fun j => s.wire j == dst j)
    then (if s.sign then -(ψ p) else ψ p) else 0).foldr (· + ·) 0

theorem coherent {k n : Nat} {gs : List Gate} {table : List Nat}
    (h : Implements k n gs table) {A : Type} [Zero A] [Neg A] [Add A]
    (ψ : Pair k → A) (inputs : List (Pair k)) (dst : Nat → Bool) :
    amplitude n (fun p => run scalar gs (basis k p.1.val p.2.val)) ψ inputs dst =
    amplitude n (fun p => basis k p.1.val ((p.2.val + table.getD p.1.val 0) % 2^k))
      ψ inputs dst := by
  unfold amplitude
  congr 1
  apply List.map_congr_left
  intro p _
  obtain ⟨clean, phase, eq⟩ := h.2.2.2.2 p.1.val p.2.val p.1.isLt p.2.isLt
  have same : (List.range n).all (fun j =>
      (run scalar gs (basis k p.1.val p.2.val)).wire j == dst j) =
    (List.range n).all (fun j =>
      word k p.1.val ((p.2.val + table.getD p.1.val 0) % 2^k) j == dst j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h j hj => by rw [← eq j hj]; exact h j hj,
           fun h j hj => by rw [eq j hj]; exact h j hj⟩
  simp only [clean, phase, same]
  rfl

end QForge
