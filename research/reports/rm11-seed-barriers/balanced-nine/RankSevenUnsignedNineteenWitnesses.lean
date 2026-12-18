import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace RankSevenUnsignedNineteen

def char (x y : Nat) : Int :=
  if ((List.range 7).filter (fun i => x.testBit i && y.testBit i)).length % 2 == 0 then 1 else -1

def walsh (A : List Nat) (y : Nat) : Int :=
  (A.map fun x => char x y).sum

def q (y : Nat) : Bool := y.testBit 0 && y.testBit 1

def palette (z : Int) (b : Bool) : Bool :=
  if b then z == -3 || z == 5 else z == -7 || z == 1 || z == 9

def check (A D : List Nat) : Bool :=
  let Y := (List.range 128).drop 1
  let T := fun y => walsh A y + 2 * walsh D y
  (A.length == 19) && (D.length == 7) &&
  A.all (· < 128) && D.all (· < 128) &&
  (A.eraseDups.length == A.length) && (D.eraseDups.length == D.length) &&
  (!A.contains 0) && D.contains 0 && A.all (fun x => !D.contains x) &&
  (A.foldl Nat.xor 0 == 0) &&
  Y.all (fun y => palette (T y) (q y)) &&
  ((Y.filter fun y => T y == 1).length == 31)

def A0 : List Nat := [1, 4, 5, 8, 9, 12, 13, 16, 17, 22, 23, 32, 33, 38, 39, 64, 65, 66, 67]
def D0 : List Nat := [0, 87, 92, 98, 104, 121, 123]
theorem witness0 : check A0 D0 = true := by decide
#print axioms witness0

def A1 : List Nat := [1, 4, 5, 8, 9, 12, 13, 16, 17, 22, 23, 32, 33, 38, 39, 64, 65, 66, 67]
def D1 : List Nat := [0, 84, 95, 97, 107, 120, 122]
theorem witness1 : check A1 D1 = true := by decide
#print axioms witness1

def A2 : List Nat := [1, 2, 3, 4, 5, 8, 9, 16, 17, 28, 29, 32, 33, 46, 47, 64, 65, 78, 79]
def D2 : List Nat := [0, 41, 63, 69, 82, 116, 118]
theorem witness2 : check A2 D2 = true := by decide
#print axioms witness2

def A3 : List Nat := [1, 2, 3, 4, 5, 8, 9, 16, 17, 28, 29, 32, 33, 46, 47, 64, 65, 78, 79]
def D3 : List Nat := [0, 42, 60, 70, 81, 117, 119]
theorem witness3 : check A3 D3 = true := by decide
#print axioms witness3

end RankSevenUnsignedNineteen
