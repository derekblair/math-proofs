import Mathlib.Tactic

/-! Finite verification of the stronger, discrete matched-support criterion.
For two one/two-vertex components and an anchor order, we condition on how
many of their combined vertices occupy each anchor gap, not on real times. -/

namespace TwoAnchorMatchedFibers

def sz (t : Nat) := if t < 9 then 1 else 2
def ports (t : Nat) : Nat × Nat :=
  if t < 9 then (t/3,t%3) else ((t-9)/5,(t-9)%5)

def fits (t : Nat) (rev : Bool) (x y : Nat) : Bool :=
  let (a,b) := ports t
  let atPort (v r : Nat) :=
    let j := if (v-1)/2 = 0 then x else y
    v == 0 || if v%2 == 1 then r ≤ j else j < r
  atPort a (if rev then 2 else 1) && atPort b (if rev then 1 else 2)

def localAllocations (t : Nat) (r : Bool) : List (List Nat) :=
  if sz t == 1 then ((List.range 3).filter fun x => fits t r x x).map fun x => [x]
  else (List.range 3).flatMap fun x =>
    ((List.range 3).filter fun y => x ≤ y && fits t r x y).map fun y => [x,y]

def effective (P : List (List Nat)) (i : Nat) : Nat × Nat :=
  let a := P.map fun p => p[i]!
  (a.foldl min 3, (a.foldl max 0)+1)

def whenMatched (t u : Nat) (r : Bool) (i j : Nat) : Bool :=
  let a := localAllocations t r
  let b := localAllocations u r
  !a.isEmpty && !b.isEmpty && (sz t == 1 || sz u == 1 || i == j) &&
    effective a i == effective b j

def edges (t base : Nat) : List (Nat × Nat) :=
  let (a,b) := ports t
  let edge (v anchor : Nat) :=
    let j := base+(v-1)/2
    if v == 0 then [] else [if v%2 == 1 then (anchor,j) else (j,anchor)]
  (if sz t == 2 then [(base,base+1)] else []) ++ edge a 0 ++ edge b 1

def balancedFibers (Q : List (List Nat)) (t u : Nat) (r : Bool) (i j : Nat) : Bool :=
  let off := 2+sz t
  let E := (if r then [(1,0)] else [(0,1)]) ++ edges t 2 ++ edges u off
  let Q := Q.filter (fun O => E.all fun (a,b) => O.idxOf a < O.idxOf b)
  let rows := Q.foldl (fun (R : Array (Nat × Nat)) O =>
    let g := 6*O.idxOf 0 + O.idxOf 1
    let (n,c) := R[g]!
    R.set! g (n+1,c+(if O.idxOf (2+i) < O.idxOf (off+j) then 1 else 0)))
    (Array.replicate 36 (0,0))
  !Q.isEmpty && rows.all (fun (n,c) => n ≤ 3*c && 3*c ≤ 2*n)

def insertAnywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (insertAnywhere x ys).map (y :: ·)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (perms xs).flatMap (insertAnywhere x)

def run (r : Bool) : Bool :=
  let P4 := perms (List.range 4)
  let P5 := perms (List.range 5)
  let P6 := perms (List.range 6)
  (List.range 34).all fun t =>
    (List.range 34).all fun u => (u ≤ t) ||
     ((List.range (sz t)).all fun i =>
      (List.range (sz u)).all fun j =>
       !whenMatched t u r i j ||
        balancedFibers (if sz t+sz u == 2 then P4 else if sz t+sz u == 3 then P5 else P6) t u r i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem bothOrders : (run false && run true) = true := by decide +kernel

#print axioms bothOrders
end TwoAnchorMatchedFibers
