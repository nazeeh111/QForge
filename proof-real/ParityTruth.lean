import Std

/-!
A map on Boolean words of degree at most two is determined by its values
on words of Hamming weight at most two. This uses third differences and
does not require the truth table on 100 input wires.
-/
namespace Parity
set_option maxHeartbeats 1800000
abbrev Wire := Fin 100
abbrev Point := Wire → Bool
abbrev Test := Fin 101
abbrev Form := Point → Bool

def empty : Point := fun _ => false
def atom (i : Test) : Point := fun j => decide (i.val = j.val)
def plus (a b : Point) : Point := fun i => a i ^^ b i
def sample (a b : Test) := plus (atom a) (atom b)
def nul : Test := ⟨100, by decide⟩

def Affine (f : Form) : Prop :=
  ∀ u v, f (plus u v) = (f u ^^ f v ^^ f empty)

def Quad (f : Form) : Prop :=
  ∀ x y z, f (plus (plus x y) z) =
    (f (plus x y) ^^ f (plus x z) ^^ f (plus y z) ^^ f x ^^ f y ^^ f z ^^ f empty)

theorem coordinate (i : Wire) : Affine (fun q => q i) := by
  intro a b
  simp [plus,empty]

theorem fixed (b : Bool) : Affine (fun _ => b) := by
  intro u v
  simp

theorem Affine.add {f g : Form} (hf : Affine f) (hg : Affine g) :
    Affine (fun v => f v ^^ g v) := by
  have rule : ∀ a b c d e k : Bool,
      ((a ^^ b ^^ c) ^^ (d ^^ e ^^ k)) = ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ k)) := by
    decide +kernel
  intro u v
  dsimp only
  rw [hf u v,hg u v]
  exact rule _ _ _ _ _ _

theorem Affine.product {f g : Form} (hf : Affine f) (hg : Affine g) :
    Quad (fun v => f v && g v) := by
  have rule : ∀ a b c d i j k l : Bool,
    (((a ^^ b ^^ d) ^^ c ^^ d) && ((i ^^ j ^^ l) ^^ k ^^ l)) =
      (((a ^^ b ^^ d) && (i ^^ j ^^ l)) ^^ ((a ^^ c ^^ d) && (i ^^ k ^^ l)) ^^
       ((b ^^ c ^^ d) && (j ^^ k ^^ l)) ^^ (a && i) ^^ (b && j) ^^ (c && k) ^^ (d && l)) := by
    decide +kernel
  intro x y z
  dsimp only
  rw [hf _ z,hg _ z,hf x y,hg x y,hf x z,hg x z,hf y z,hg y z]
  exact rule _ _ _ _ _ _ _ _

theorem Affine.quad {f : Form} (h : Affine f) : Quad f := by
  simpa using h.product (fixed true)

theorem Quad.add {f g : Form} (hf : Quad f) (hg : Quad g) :
    Quad (fun x => f x ^^ g x) := by
  intro x y z
  dsimp only
  rw [hf x y z,hg x y z]
  have combine {a b c d e k : Bool} (h : (a ^^ c) = e) (h' : (b ^^ d) = k) :
      ((a ^^ b) ^^ (c ^^ d)) = (e ^^ k) := by
    rw [← h, ← h']
    exact (show ∀ i j s t : Bool, ((i ^^ j) ^^ (s ^^ t)) =
      ((i ^^ s) ^^ (j ^^ t)) by decide) a b c d
  repeat' first | rfl | apply combine

theorem nul_empty : atom nul = empty := by
  funext j
  have h : j.val ≠ 100 := by omega
  change decide (100 = j.val) = false
  exact decide_eq_false (Ne.symm h)

theorem sample_single (i : Test) : sample i nul = atom i := by
  funext j
  simp [sample,nul_empty,plus,empty]

def upto (x : Point) (n : Nat) : Point := fun i => if i.val < n then x i else false

theorem upto_next (x : Point) (n : Nat) (hn : n < 100) :
    ∃ i : Test, upto x (n+1) = plus (upto x n) (atom i) := by
  by_cases h : x ⟨n,hn⟩ = true
  · refine ⟨⟨n,by omega⟩,?_⟩
    funext j
    by_cases e : j.val=n
    · have eq : j = ⟨n,hn⟩ := Fin.ext e
      subst j
      simp [upto,plus,atom,h]
    · have le : j.val < n+1 ↔ j.val < n := by omega
      simp [upto,plus,atom,le,Ne.symm e]
  · refine ⟨nul,?_⟩
    funext j
    by_cases e : j.val=n
    · have eq : j = ⟨n,hn⟩ := Fin.ext e
      subst j
      simp [upto,plus,nul_empty,empty,h]
    · have le : j.val < n+1 ↔ j.val < n := by omega
      simp [upto,plus,nul_empty,empty,le]

theorem Quad.vanish {f : Form} (h : Quad f) (tests : ∀ i j, f (sample i j) = false) (x : Point) :
    f x = false := by
  have single (i : Test) : f (atom i) = false := by rw [← sample_single i,tests]
  have zero : f empty = false := by rw [← nul_empty,single]
  have step : ∀ n, n ≤ 100 → f (upto x n) = false ∧
      ∀ j, f (plus (upto x n) (atom j)) = false := by
    intro n
    induction n with
    | zero =>
      intro _
      have e : upto x 0 = empty := by funext i; simp [upto,empty]
      rw [e]
      refine ⟨zero,fun j => ?_⟩
      rw [show plus empty (atom j) = atom j by funext l; simp [plus,empty], single]
    | succ n ih =>
      intro hn
      obtain ⟨i,he⟩ := upto_next x n (by omega)
      obtain ⟨hx,ha⟩ := ih (by omega)
      rw [he]
      refine ⟨ha i,fun j => ?_⟩
      rw [h,ha i,ha j,show f (plus (atom i) (atom j)) = false from tests i j,hx,single,single,zero]
      rfl
  have e : upto x 100 = x := by funext i; simp [upto,i.isLt]
  exact e ▸ (step 100 (Nat.le_refl 100)).1

theorem determine {f g : Form} (hf : Quad f) (hg : Quad g)
    (tests : ∀ i j, f (sample i j) = g (sample i j)) : f = g := by
  funext x
  have h := (hf.add hg).vanish (by intro i j; simp [tests]) x
  simpa using h

#print axioms determine
end Parity
