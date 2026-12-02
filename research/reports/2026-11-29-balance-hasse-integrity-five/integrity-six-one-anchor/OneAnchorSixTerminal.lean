import Mathlib.Tactic

namespace OneAnchorSixTerminal

abbrev Counts := List (Nat × Nat)

def insertAnywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (insertAnywhere x ys).map (y :: ·)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (perms xs).flatMap (insertAnywhere x)

def localOrders (P : List Nat) : List (List Nat) :=
  let V := List.range P.length
  (perms V).filter fun O =>
    V.all fun b => V.all fun a => !(P[b]!.testBit a) || O.idxOf a < O.idxOf b

def localMass (P : List Nat) (event : Option Nat) : Counts :=
  let rows := (localOrders P).filter fun O =>
    match event with
    | none => true
    | some x => O.idxOf 0 < O.idxOf x
  ((List.range P.length).map fun n => (n,(rows.filter fun O => O.idxOf 0 == n).length))
    |>.filter (fun x => x.2 != 0)

def assemble (P Q : Counts) (p q : Nat) : Counts :=
  P.flatMap fun (i,a) => Q.map fun (j,b) =>
      (i+j,a*b*(i+j).choose i*(p-i+q-j).choose (p-i))

def counts (parts : List (List Nat)) (event : Option Nat) : Nat :=
  let (rows,_,_) := parts.foldl (fun (acc,p,theEvent) P =>
     (assemble acc (localMass P theEvent) p (P.length-1), p+P.length-1, none)) ([(0,1)],0,event)
  (rows.map Prod.snd).sum

def fixtureData : List (List (List Nat) × Nat × Nat × Nat) :=
[
  ([[2, 0, 2, 7], [0, 0, 1, 2, 10, 31], [6, 0, 2, 2, 10, 26]],2,817068,408534),
  ([[2, 0, 2, 7], [0, 0, 1, 2, 10, 31], [6, 0, 2, 2, 10, 30]],2,791658,399756),
  ([[2, 0, 2, 7], [0, 0, 2, 3, 6, 31], [6, 0, 2, 2, 10, 26]],2,791658,391902),
  ([[2, 0, 2, 7], [0, 0, 2, 3, 6, 31], [6, 0, 2, 2, 10, 30]],2,766500,383250),
  ([[2, 0, 0, 2, 6, 15], [0, 0, 2, 3, 11, 31], [14, 0, 2, 6, 2, 30]],3,23743104,11871552),
  ([[14, 0, 0, 2, 2, 22], [0, 0, 1, 2, 3, 15]],4,7943,3033),
  ([[2, 0, 0, 2, 7, 31], [0, 1, 3, 7, 15, 31]],2,721,434),
  ([[6, 0, 2, 2, 6, 15], [62, 0, 2, 6, 14, 30]],4,721,287)
]

def checkRow (r : List (List Nat) × Nat × Nat × Nat) : Bool :=
  let (P,x,e,c) := r
  counts P none == e && counts P (some x) == c && e ≤ 3*c && 3*c ≤ 2*e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem all_terminal_counts : fixtureData.all checkRow = true := by
  decide +kernel

#print axioms all_terminal_counts
end OneAnchorSixTerminal
