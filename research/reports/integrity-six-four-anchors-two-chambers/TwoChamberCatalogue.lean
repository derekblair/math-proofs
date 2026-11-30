import Mathlib

namespace TwoChamberCatalogue

def pred (diamond : Bool) : List Nat :=
  if diamond then [0,1,11,1] else [0,1,3,3]

def configs (b : Nat) : List (List Nat) :=
  (List.range b).flatMap fun a =>
    (List.range b).flatMap fun c =>
      (List.range b).flatMap fun d =>
        (List.range b).map fun e => [a,c,d,e]

def anchorOK (a : List Nat) (mask : Nat) : List Nat → Bool
  | [] => mask == 15
  | i :: t => ((a[i]! &&& mask) == a[i]!) &&
      anchorOK a (mask ||| (1 <<< i)) t

def orders (diamond : Bool) : List (List Nat) :=
  (configs 4).filter (anchorOK (pred diamond) 0)

def setBit (p : List Nat) (i val : Nat) : List Nat :=
  p.set i (p[i]! ||| val)

def attachment (diamond paired : Bool) (c : List Nat) : List Nat :=
  let base := pred diamond ++ (if paired then [0,16] else [0])
  ((List.range 4).zip c).foldl (fun p (i,z) =>
    let bit := 1 <<< i
    let p1 := if paired && (z == 1 || z == 2) then setBit p 5 bit else p
    let p2 := if z == 1 then setBit p1 4 bit else p1
    let p3 := if (paired && (z == 3 || z == 4)) || (!paired && z == 2) then
        setBit p2 i 16 else p2
    if paired && z == 4 then setBit p3 i 32 else p3) base

def valid (p : List Nat) : Bool :=
  (List.range p.length).all fun j =>
    !(p[j]!).testBit j &&
    (List.range p.length).all fun i =>
      !(p[j]!).testBit i || ((p[i]! &&& p[j]!) == p[i]!)

def count (diamond paired : Bool) :=
  ((configs (if paired then 5 else 3)).filter fun c =>
    (paired || (c.any (· != 0))) && valid (attachment diamond paired c)).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orderedAnchorChambers :
    orders false = [[0,1,2,3],[0,1,3,2]] ∧
    orders true = [[0,1,3,2],[0,3,1,2]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalizedCatalogue :
    count false false = 17 ∧ count false true = 95 ∧
    count true false = 17 ∧ count true true = 95 := by decide

theorem packedCoefficientSafety :
    (5 : Nat)^25 < 2^64 ∧ 3 * 2^12 * (29 : Nat).factorial < 2^128 := by decide

#print axioms orderedAnchorChambers
#print axioms normalizedCatalogue
#print axioms packedCoefficientSafety
end TwoChamberCatalogue
