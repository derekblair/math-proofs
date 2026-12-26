import Lean

namespace RankEightProjection

def chi (x y : Nat) : Int :=
  if (List.range 8).foldl (fun s j => s != (x.testBit j && y.testBit j)) false
  then -1 else 1

def high : List Nat := [7, 11, 13, 14, 15]

def coefficient (a i : Nat) : Int := (Int.ofNat ((a / (3 ^ i)) % 3)) - 1

def inverseNumerator (a x : Nat) : Int :=
  20 + 4 * ((high.zipIdx).map fun (h,j) => coefficient a j * chi x h).sum

def integral (a : Nat) : Bool :=
  (List.range 16).all fun x =>
    let z := inverseNumerator a x
    decide (0 ≤ z) && decide (z % 16 = 0)

def shape (a : Nat) : Bool :=
  let z := (List.range 16).map (inverseNumerator a)
  z.all (fun x => x == 0 || x == 16 || x == 32) &&
    decide (z.count 0 = 1) && decide (z.count 16 = 10) && decide (z.count 32 = 5)

def projectedWitness (a : Nat) : Bool :=
  let c := (List.range 5).map (coefficient a)
  (c.all fun x => x != 0) && decide (c.count (-1) % 2 = 1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem classification :
    (List.range 243).all (fun a => integral a == projectedWitness a) = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem fiberShape :
    (List.range 243).all (fun a => !integral a || shape a) = true := by decide

def S : List Nat := [16,32,48,64,80,96,112,1,2,4,8]
def T : List Nat := [80,32,33,114,115,20,69,118,71,55,40,9,58,11,75,124,125,29,110,94]
def points : List Nat := S ++ T.map (128 + ·)
def cutWeight (y : Nat) : Nat := (points.filter (fun x => chi x y == -1)).length

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem witnessWithMinEleven :
    (points.eraseDups.length == 31 && points.all (fun x => decide (x < 256)) &&
    ((List.range 255).map (· + 1)).all (fun y => decide (11 ≤ cutWeight y ∧ cutWeight y ≤ 20)) &&
    ((List.range 255).map (· + 1)).any (fun y => cutWeight y == 11 || cutWeight y == 20)) = true := by decide

#print axioms classification
#print axioms fiberShape
#print axioms witnessWithMinEleven

end RankEightProjection
