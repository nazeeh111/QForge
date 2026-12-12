import ParitySamples

/-! A symbolic checker for X, CX, Z, CZ, T and inverse T circuits.
The state records an affine wire map, a quadratic sign, and the two
lists of wire values visited by phase gates. -/
namespace Parity
set_option maxHeartbeats 1000000

inductive Gate where
  | x (a : Wire)
  | cx (a b : Wire)
  | z (a : Wire)
  | cz (a b : Wire)
  | t (a : Wire)
  | tdg (a : Wire)
deriving DecidableEq, Repr

structure Store (A : Type) where
  bit : Wire → A
  sign : A
  pos : List A
  neg : List A

structure Algebra (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A

def put (bits : Wire → A) (i : Wire) (v : A) : Wire → A :=
  fun j => if j=i then v else bits j

def step (l : Algebra A) (s : Store A) : Gate → Store A
  | .x a => { s with bit := put s.bit a (l.add (s.bit a) l.one) }
  | .cx a b => { s with bit := put s.bit b (l.add (s.bit a) (s.bit b)) }
  | .z a => { s with sign := l.add s.sign (s.bit a) }
  | .cz a b => { s with sign := l.add s.sign (l.mul (s.bit a) (s.bit b)) }
  | .t a => { s with pos := s.bit a :: s.pos }
  | .tdg a => { s with neg := s.bit a :: s.neg }

def scalars : Algebra Bool := ⟨false,true,Bool.xor,Bool.and⟩
def parallel : Algebra Nat := ⟨0,highs,(· ^^^ ·),(· &&& ·)⟩
def symbols : Algebra Form := ⟨fun _ => false, fun _ => true,
  fun f g x => f x ^^ g x, fun f g x => f x && g x⟩

def start (l : Algebra A) (b : Wire → A) : Store A := ⟨b,l.zero,[],[]⟩
def map (f : A → B) (s : Store A) : Store B :=
  ⟨fun i => f (s.bit i), f s.sign, s.pos.map f, s.neg.map f⟩
def atPoint (q : Point) (f : Form) := f q

theorem map_put (f : A → B) (q : Wire → A) (j : Wire) (v : A) :
    (fun i => f (put q j v i)) = put (fun i => f (q i)) j (f v) := by
  funext i; by_cases h : i=j <;> simp [put,h]

theorem at_step (x : Point) (s : Store Form) (g : Gate) :
    map (atPoint x) (step symbols s g) = step scalars (map (atPoint x) s) g := by
  cases g <;> simp only [step,map,map_put,List.map_cons] <;> rfl

theorem at_fold (x : Point) (s : Store Form) (gs : List Gate) :
    map (atPoint x) (gs.foldl (step symbols) s) =
      gs.foldl (step scalars) (map (atPoint x) s) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons,List.foldl_cons,ih,at_step]

def simulation (x : Point) (gs : List Gate) :=
  gs.foldl (step scalars) (start scalars x)
def expressions (gs : List Gate) :=
  gs.foldl (step symbols) (start symbols (fun i q => q i))
def packed (gs : List Gate) :=
  gs.foldl (step parallel) (start parallel packedWire)

theorem at_simulation (x : Point) (gs : List Gate) :
    map (atPoint x) (expressions gs) = simulation x gs := by
  rw [expressions, at_fold]
  rfl

def Rep (f : Form) (v : Nat) := Quad f ∧ Samples f v

inductive Related (R : Form → Nat → Prop) : List Form → List Nat → Prop
  | nil : Related R [] []
  | cons {a b fs ns} : R a b → Related R fs ns → Related R (a::fs) (b::ns)

structure Corresponds (a : Store Form) (b : Store Nat) : Prop where
  affine : ∀ i, Affine (a.bit i)
  bits : ∀ i, Samples (a.bit i) (b.bit i)
  sign : Rep a.sign b.sign
  pos : Related Rep a.pos b.pos
  neg : Related Rep a.neg b.neg

theorem lifted {a : Store Form} {b : Store Nat} (h : Corresponds a b) (g : Gate) :
    Corresponds (step symbols a g) (step parallel b g) := by
  cases g with
  | x i =>
    refine ⟨?_,?_,h.sign,h.pos,h.neg⟩
    · intro j; by_cases t : j=i
      · subst j; simpa only [step,put,if_true,symbols] using (h.affine i).add (fixed true)
      · simpa only [step,put,if_neg t] using h.affine j
    · intro j; by_cases t : j=i
      · subst j; simpa only [step,put,if_true,symbols,parallel] using xor_ok (h.bits i) yes_ok
      · simpa only [step,put,if_neg t] using h.bits j
  | cx i k =>
    refine ⟨?_,?_,h.sign,h.pos,h.neg⟩
    · intro j; by_cases t : j=k
      · subst j; simpa only [step,put,if_true,symbols] using (h.affine i).add (h.affine k)
      · simpa only [step,put,if_neg t] using h.affine j
    · intro j; by_cases t : j=k
      · subst j; simpa only [step,put,if_true,symbols,parallel] using xor_ok (h.bits i) (h.bits k)
      · simpa only [step,put,if_neg t] using h.bits j
  | z i =>
    exact ⟨h.affine,h.bits,⟨h.sign.1.add (h.affine i).quad,
      xor_ok h.sign.2 (h.bits i)⟩,h.pos,h.neg⟩
  | cz i k =>
    exact ⟨h.affine,h.bits,⟨h.sign.1.add ((h.affine i).product (h.affine k)),
      xor_ok h.sign.2 (and_ok (h.bits i) (h.bits k))⟩,h.pos,h.neg⟩
  | t i =>
    exact ⟨h.affine,h.bits,h.sign,.cons ⟨(h.affine i).quad,h.bits i⟩ h.pos,h.neg⟩
  | tdg i =>
    exact ⟨h.affine,h.bits,h.sign,h.pos,.cons ⟨(h.affine i).quad,h.bits i⟩ h.neg⟩

theorem corresponds (gs : List Gate) : Corresponds (expressions gs) (packed gs) := by
  suffices ∀ (s : Store Form) (t : Store Nat), Corresponds s t →
      Corresponds (gs.foldl (step symbols) s) (gs.foldl (step parallel) t) by
    exact this _ _ ⟨coordinate,wire_ok,⟨(fixed false).quad,no_ok⟩,.nil,.nil⟩
  intro s t h
  induction gs generalizing s t with
  | nil => exact h
  | cons g gs ih => exact ih _ _ (lifted h g)

#print axioms corresponds
end Parity
