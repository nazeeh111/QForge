import WireDigits
import WireTree
import WireLookup

/-!
The actual Q2.23 add-oracle. Definitions use physical little-endian labels
throughout. The inverse operation reverses a list and exchanges each gate
with its exact signed inverse. Only the materialized instruction stream
crosses the Lean-to-file boundary.
-/
namespace WideAtan
open QForge Wires

def acc := List.range 25
def data := List.range' 25 25
def mag := List.range' 25 24
def offs := List.range' 25 13
def addr := List.range' 38 11
def aux := List.range' 50 50
def slopeReg := List.range' 86 13
def prodReg := List.range' 50 36
def high := List.range' 61 25
def ext := 24 :: prodReg
def borrowed := List.range 24
def topDst := List.range' 62 24
def bottom := 24 :: List.range' 50 12

def mirror := Wires.reflect mag acc (List.range' 50 23) 49

def multiply : Code :=
  digits slopeReg borrowed offs ext ++
  back (correction false slopeReg (List.range 11) topDst 99) ++
  correction true slopeReg borrowed ext 99 ++
  back (padded offs (List.range 10) topDst 99)

def accumulate : Code :=
  padded (List.range' 64 22) [25,26] acc 99 ++
  back (padded [85] [25] [22,23,24] 99)

def addMagnitude := tree mag acc (List.range' 50 24) none

end WideAtan
