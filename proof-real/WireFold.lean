import WireLogic

/-! Negation under a retained sign and controlled complementation.
Every carry in the incrementer is erased only on the product subspace. -/
namespace Wires
open QForge

def enable : Option ℕ → Bool → Bool
  | none, _ => true
  | some _, u => u

def own : Option ℕ → Bool → Bag
  | none, _ => 0
  | some i, u => bit i u

def toggle (ctrl : Option ℕ) (i : ℕ) : Gate :=
  match ctrl with
  | none => .x i
  | some c => .cx c i

theorem toggle_ok (ctrl : Option ℕ) (i : ℕ) (u v : Bool) :
    Flow [toggle ctrl i] (bit i v + own ctrl u)
      (bit i (v ^^ enable ctrl u) + own ctrl u) false := by
  cases ctrl with
  | none => simp [toggle, own, enable]; exact .x i v
  | some c => exact .cx c i u v

def flipWord (e : Bool) (x : ℤ) : ℤ := if e then -1-x else x

theorem flip_low (e : Bool) (x : ℤ) :
    low (flipWord e x) = (low x ^^ e) ∧ flipWord e x / 2 = flipWord e (x/2) := by
  cases e <;> simp [flipWord,low_not]
  omega

def fan (ctrl : Option ℕ) (l : List ℕ) := l.map (toggle ctrl)

theorem fan_ok (ctrl : Option ℕ) (l : List ℕ) (u : Bool) (x : ℤ) :
    Flow (fan ctrl l) (reg l x + own ctrl u)
      (reg l (flipWord (enable ctrl u) x) + own ctrl u) false := by
  induction l generalizing x with
  | nil => exact .skip _
  | cons i l ih =>
    have f := (toggle_ok ctrl i u (low x)).frame (reg l (x/2))
    have g := (ih (x/2)).frame (bit i (low x ^^ enable ctrl u))
    rw [reg_cons, reg_cons, (flip_low _ _).1, (flip_low _ _).2]
    exact (f.link g (by ac_rfl)).arrange (by ac_rfl) (by ac_rfl)

def inc : List ℕ → List ℕ → ℕ → Code
  | [i], _, c => [.cx c i]
  | i::j::l, t::ts, c =>
      [.make c i t] ++ inc (j::l) ts t ++ [.erase c i t, .cx c i]
  | _, _, _ => []

theorem incr_lane (x : ℤ) (u : Bool) :
    (x + val u) / 2 = x/2 + val (u && low x) := by
  cases u <;> simp [val, low]
  split <;> omega

theorem inc_ok (l ts : List ℕ) (c : ℕ) (u : Bool) (x : ℤ)
    (h : l.length = ts.length+1) :
    Flow (inc l ts c) (reg l x + reg ts 0 + bit c u)
      (reg l (x + val u) + reg ts 0 + bit c u) false := by
  induction ts generalizing l c u x with
  | nil =>
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp h
    simp only [reg_nil, add_zero, reg_single, low_add, low_bit]
    exact .cx c i u (low x)
  | cons t ts ih =>
    match l with
    | [] => simp at h
    | [_] => simp at h
    | i::j::l =>
      have hn : (j::l).length = ts.length+1 := by simpa using h
      have f := (Flow.make c i t u (low x)).frame (reg (j::l) (x/2) + reg ts 0)
      have g := (ih (j::l) t (u && low x) (x/2) hn).frame (bit c u + bit i (low x))
      have k := (Flow.erase c i t u (low x)).frame
        (reg (j::l) (x/2 + val (u && low x)) + reg ts 0)
      have a := (Flow.cx c i u (low x)).frame
        (reg (j::l) (x/2 + val (u && low x)) + reg ts 0 + bit t false)
      have m := (f.link g (by ac_rfl)).link (k.link a (by ac_rfl)) (by ac_rfl)
      rw [reg_cons, reg_cons t, reg_cons i _ (x+val u), low_add, low_bit, incr_lane]
      change Flow _ (_ + (bit t false + reg ts 0) + _) (_ + (bit t false + reg ts 0) + _) _
      exact m.arrange (by ac_rfl) (by ac_rfl)

def reflect (l b ts : List ℕ) (c : ℕ) : Code :=
  fan (some c) l ++ fan (some c) b ++ inc l ts c

def negIf (u : Bool) (x : ℤ) := if u then -x else x

theorem reflect_ok (l b ts : List ℕ) (c : ℕ) (u : Bool) (x y : ℤ)
    (h : l.length = ts.length+1) :
    Flow (reflect l b ts c) (reg l x + reg b y + reg ts 0 + bit c u)
      (reg l (negIf u x) + reg b (flipWord u y) + reg ts 0 + bit c u) false := by
  have f := (fan_ok (some c) l u x).frame (reg b y + reg ts 0)
  have g := (fan_ok (some c) b u y).frame (reg l (flipWord u x) + reg ts 0)
  simp only [own,enable] at f g
  have k := (inc_ok l ts c u (flipWord u x) h).frame (reg b (flipWord u y))
  rw [show flipWord u x + val u = negIf u x by cases u <;> simp [flipWord, val, negIf]; omega] at k
  exact ((f.link g (by ac_rfl)).link k (by ac_rfl)).arrange (by ac_rfl) (by ac_rfl)

#print axioms reflect_ok
end Wires
