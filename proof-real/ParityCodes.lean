import ParityCheck

/-! A finite instruction encoding. The least significant digit is the
last gate applied. Each base-65536 digit holds one instruction. -/
namespace Parity

def decodeGate (n : Nat) : Gate :=
  let b : Wire := ⟨n%100, Nat.mod_lt _ (by decide)⟩
  let a : Wire := ⟨(n/100)%100,Nat.mod_lt _ (by decide)⟩
  match n/10000 with
  | 0 => .x a
  | 1 => .cx a b
  | 2 => .z a
  | 3 => .cz a b
  | 4 => .t a
  | _ => .tdg a

def readBack : Nat → Nat → List Gate
  | 0, _ => []
  | n+1, v => decodeGate (v % 65536) :: readBack n (v / 65536)

structure Item where
  controlled : Bool
  sizeA : Nat
  a : Nat
  sizeB : Nat
  b : Nat

def Item.left (i : Item) := readBack i.sizeA i.a
def Item.right (i : Item) := readBack i.sizeB i.b

def accept (i : Item) : Bool := check i.left i.right
end Parity
