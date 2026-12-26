import Lean

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace BalancedNine.SyntheticLive

def short : List Nat := [0,1,2,4,8,16,32,57,64,71]
def long : List Nat := [0,3,17,21,27,30,37,50,55,59,63,69,77,81,89,100,102,104,119,126,127]
def negativeMask : Nat := 1001927

def character (x y : Nat) : Int :=
  let z := x &&& y
  let t := z ^^^ (z >>> 4)
  let u := t ^^^ (t >>> 2)
  let v := u ^^^ (u >>> 1)
  if v &&& 1 == 0
  then 1 else -1

def unsigned (s : List Nat) (y : Nat) : Int := (s.map (fun x => character x y)).sum

def signedLong (y : Nat) : Int :=
  (long.zipIdx.map (fun (x,i) =>
    if (negativeMask >>> i) &&& 1 == 1 then -(character x y) else character x y)).sum

def cutOK (y : Nat) : Bool :=
  y == 0 || decide ((unsigned short y).natAbs + (unsigned long y).natAbs ≤ 11)

def spectralNonzero (y : Nat) : Bool := signedLong y % 3 != 0

def desired (M : Array Nat) (s : Array Nat) (y : Nat) : Bool :=
  let h := y % 4
  ((M[h]! >>> Nat.xor (y / 4) s[h]!) &&& 1) == 1

def defect (M s : Array Nat) : Nat :=
  ((List.range 128).map (fun y =>
    if desired M s y
    then if spectralNonzero y then 0 else 2
    else if spectralNonzero y then 1 else 0)).sum

theorem physical_bound : (List.range 128).all cutOK = true := by decide

theorem synthetic_exact :
    defect #[0xf658bf1,0x1b3a7363,0x16cd5cea,0x19bf7583] #[31,11,19,29] = 0 := by decide

theorem original_rejected :
    defect #[0x31556,0x33f566a,0x34002,0x33f566a] #[0,31,17,0] = 75 := by decide

#print axioms physical_bound
#print axioms synthetic_exact
#print axioms original_rejected

end BalancedNine.SyntheticLive
