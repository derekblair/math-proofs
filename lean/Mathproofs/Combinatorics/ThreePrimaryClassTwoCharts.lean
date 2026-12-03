import Mathproofs.Combinatorics.NonregularThetaUniversalSeven

namespace Mathproofs.ThreePrimaryClassTwoCharts
open Mathproofs.NonregularThetaCubic Mathproofs.NonregularThetaMixed Mathproofs.NonregularThetaUniversalSeven
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Site := Nat × Raw
abbrev Signature := Raw ⊕ (Int × Int × Int × Int)

def rawLift : Nat → Raw → List Nat → List Site
  | a,g,[] => [(a,g)]
  | a,g,b::w =>
    match edges.find? (fun e => e.1 == (a,b)) with
    | none => []
    | some e => (a,g)::rawLift b (rawMul g e.2) w

def canonical (x y z : Int) : Raw :=
  if decide (x < 0) || (x == 0 && decide (y < 0)) || (x == 0 && y == 0 && decide (z < 0)) then
    (-x,-y,-z+x*y)
  else (x,y,z)

def allDifferences : List Site → List Raw
  | [] => []
  | (a,(x,y,z))::w =>
    (w.filterMap fun (b,(u,v,s)) =>
      if a == b then some (canonical (u-x) (v-y) (s-z-(u-x)*y)) else none) ++
    allDifferences w

def chart (w : List Nat) : List Raw :=
  (allDifferences (rawLift w[0]! (0,0,0) (w.drop 1))).eraseDups

def closed (w : List Nat) : Bool :=
  (rawLift w[0]! (0,0,0) (w.drop 1)).length == w.length &&
  match collect w[0]! (0,0,0,0,0) (w.drop 1 ++ [w[0]!]) with
    | none => false
    | some (x,y,c,d,e) => x == 0 && y == 0 && c == 0 && d == 0 && e == 0

def directions : List (Option (Int × Int)) :=
  [none] ++ (List.range 9).map (fun a => some (1,Int.ofNat a)) ++
    (List.range 3).map (fun b => some (3*Int.ofNat b,1))

def horizontal (g : Raw) : Bool := g.1 != 0 || g.2.1 != 0

def eligible (L : Option (Int × Int)) (d : Raw) : Bool :=
  let (x,y,_) := d
  horizontal d && match L with
  | none => x%3 == 0 && y%3 == 0
  | some (l,m) => (x*m-y*l)%9 == 0

def primitive (x y : Int) : Int := Int.ofNat (Nat.gcd x.natAbs y.natAbs)

def signature (g : Raw) : Nat × Signature :=
  let (x,y,z) := g
  let k := primitive x y
  if k%3 == 0 then (Nat.gcd k.natAbs 9,Sum.inl g) else
    let n := 2*z-x*y
    let d := Int.ofNat (Nat.gcd n.natAbs (2*k).natAbs)
    (1,Sum.inr (x/k,y/k,n/d,2*k/d))

def good9 (D : List Raw) (L : Option (Int × Int)) : Bool :=
  D.all (fun (x,y,z) =>
    if x == 0 && y == 0 then z%9 != 0 else x%9 != 0 || y%9 != 0) &&
  decide ((((D.filter (eligible L)).map signature).eraseDups.map Prod.fst).sum < 9)

def antiDiagonal9 (D : List Raw) : Bool :=
  D.all (fun (x,y,z) =>
    if x == 0 && y == 0 then z%9 != 0
    else (x%9 != 0 || y%9 != 0) && ((x+y)%9 != 0 || (x+y == 0 && x%3 != 0))) &&
  decide (((D.filter (eligible (some (1,8)))).map fun (x,y,z) =>
    let k := 2*x
    let r := ((List.range 9).find? fun j => k*Int.ofNat j%9 == 1).getD 0
    (2*z-x*y)*Int.ofNat r%9).eraseDups.length < 9)

def tail (D : List Raw) : Bool :=
  D.all (fun (x,y,z) => decide (x.natAbs <= 3) && decide (y.natAbs <= 3) &&
    if x == 0 && y == 0 then z != 0 && decide (z.natAbs <= 4)
    else primitive x y % 3 != 0) &&
  let H := ((D.filter horizontal).map signature).eraseDups
  H.all (fun (_, a) =>
    match a with
    | Sum.inl _ => false
    | Sum.inr (x,y,_,_) =>
      decide ((H.filter fun (_, b) => match b with
        | Sum.inl _ => false
        | Sum.inr (u,v,_,_) => x == u && y == v).length <= 12))


def word0 : List Nat := [0, 5, 6, 1, 2, 0, 3, 4, 1, 2, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 2, 1, 4, 3, 0, 5, 6, 1, 2, 0, 5, 6, 1, 4, 3, 0, 2, 1, 4, 3, 0, 2, 1, 6, 5, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 3, 4, 1, 6, 5, 0, 2, 1, 4, 3, 0, 5, 6, 1, 4, 3, 0, 2, 1, 6, 5, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 5, 6, 1, 4, 3, 0, 2, 1, 6, 5, 0, 3, 4, 1, 2, 0, 5, 6, 1, 4, 3, 0, 2, 1, 6, 5, 0, 2, 1, 4, 3, 0, 5, 6, 1, 4, 3]
def diffs0 : List Raw := chart word0

theorem returns0 : closed word0 = true := by decide

def word1 : List Nat := [0, 2, 1, 4, 3, 0, 5, 6, 1, 2, 0, 3, 4, 1, 2, 0, 5, 6, 1, 2, 0, 5, 6, 1, 2, 0, 3, 4, 1, 2, 0, 5, 6, 1, 4, 3, 0, 5, 6, 1, 4, 3, 0, 5, 6, 1, 2, 0, 5, 6, 1, 2, 0, 3, 4, 1, 6, 5, 0, 2, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 2, 1, 4, 3, 0, 2, 1, 6, 5, 0, 3, 4, 1, 2, 0, 5, 6, 1, 4, 3, 0, 5, 6, 1, 4, 3, 0, 2, 1, 6, 5, 0, 2, 1, 6, 5, 0, 2, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 2, 1, 4, 3]
def diffs1 : List Raw := chart word1

theorem returns1 : closed word1 = true := by decide

def word2 : List Nat := [0, 2, 1, 4, 3, 0, 2, 1, 4, 3, 0, 5, 6, 1, 2, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 2, 1, 4, 3, 0, 2, 1, 4, 3, 0, 5, 6, 1, 2, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 5, 6, 1, 2, 0, 5, 6, 1, 2, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 3, 4, 1, 6, 5, 0, 2, 1, 4, 3, 0, 5, 6, 1, 4, 3, 0, 2, 1, 4, 3, 0, 5, 6, 1, 4, 3, 0, 2, 1, 4, 3, 0, 2, 1, 4, 3]
def diffs2 : List Raw := chart word2

theorem returns2 : closed word2 = true := by decide

def word3 : List Nat := [0, 2, 1, 4, 3, 0, 5, 6, 1, 4, 3, 0, 5, 6, 1, 2, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 2, 1, 4, 3, 0, 5, 6, 1, 4, 3, 0, 5, 6, 1, 4, 3, 0, 2, 1, 4, 3, 0, 5, 6, 1, 2, 0, 3, 4, 1, 2, 0, 5, 6, 1, 4, 3, 0, 2, 1, 4, 3, 0, 2, 1, 6, 5, 0, 3, 4, 1, 2, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 6, 5, 0, 3, 4, 1, 2, 0, 5, 6, 1, 4, 3, 0, 5, 6, 1, 4, 3]
def diffs3 : List Raw := chart word3

theorem returns3 : closed word3 = true := by decide

theorem checksNine :
  (directions.filter fun L => L != some (1,8)).all
    (fun L => [diffs0,diffs1,diffs2,diffs3].any (fun D => good9 D L)) = true := by decide

theorem checksOffset : antiDiagonal9 diffs1 = true := by decide

theorem checksTail : tail diffs0 = true := by decide

#print axioms checksNine
#print axioms checksOffset
#print axioms checksTail

end Mathproofs.ThreePrimaryClassTwoCharts
