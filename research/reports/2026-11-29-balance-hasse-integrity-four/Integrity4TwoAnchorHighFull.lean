import Mathlib.Tactic

namespace Integrity4TwoAnchorHigh

def size (t : Nat) := if t < 9 then 1 else 2

def incidences (t : Nat) : Nat × Nat :=
  if t < 9 then (t / 3, t % 3) else ((t - 9) / 5, (t - 9) % 5)

def bound (a b : Nat) (reverse : Bool) (x y : Nat) : Bool :=
  let obey (v rank : Nat) :=
    let j := if (v-1)/2 = 0 then x else y
    v == 0 || if v % 2 == 1 then rank ≤ j else j < rank
  obey a (if reverse then 2 else 1) && obey b (if reverse then 1 else 2)

def allocations (t : Nat) (reverse : Bool) : List (List Nat) :=
  let (a,b) := incidences t
  if size t = 1 then
    ((List.range 3).filter fun x => bound a b reverse x x).map fun x => [x]
  else
    (List.range 3).flatMap fun x =>
      ((List.range 3).filter fun y => x ≤ y && bound a b reverse x y).map fun y => [x,y]

def addCoeff (p : List (Nat × Nat × Nat)) (x y c : Nat) : List (Nat × Nat × Nat) :=
  match p with
  | [] => [(x,y,c)]
  | (xp,yp,cp)::xs =>
    if x == xp && y == yp then (xp,yp,cp+c)::xs
    else (xp,yp,cp)::addCoeff xs x y c

def mulComponent (p : List (Nat × Nat × Nat)) (t : Nat) (rev : Bool) :=
  (allocations t rev).foldl (fun out a =>
    let x := a.count 0
    let y := a.count 1
    let mult := if size t = 2 && a.length = 2 && a[0]! != a[1]! then 2 else 1
    p.foldl (fun out (i,j,c) => addCoeff out (i+x) (j+y) (c*mult)) out) []

def fac (n : Nat) := (List.range n).foldl (fun a i => a*(i+1)) 1

def countAnchorOrder (T : List Nat) (rev : Bool) : Nat :=
  let outside := (T.map size).sum
  let pairs := (T.filter fun t => size t = 2).length
  let pol := T.foldl (fun p t => mulComponent p t rev) [(0,0,1)]
  ((pol.map fun (i,j,c) => c * fac i * fac j * fac (outside-i-j)).sum) / 2^pairs

def highTypes : List (List Nat) :=
  [[0,10,13,14,15,29,33], [1,9,13,14,15,29,33],
   [2,9,10,14,15,29,33], [3,9,10,13,15,29,33],
   [4,9,10,13,14,29,33], [6,9,10,13,14,15,33],
   [8,9,10,13,14,15,29], [9,10,13,14,15,29,33]]

def counted : List (Nat × Nat) :=
  highTypes.map fun T => (countAnchorOrder T false, countAnchorOrder T true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem exact_anchor_order_counts :
    counted = [(265140,265140), (676620,502740), (502740,676620), (502740,676620),
               (676620,676620), (676620,502740), (676620,676620), (2121120,2121120)] := by
  decide

theorem each_balanced :
    counted.all (fun (a,b) => a + b ≤ 3*a && 3*a ≤ 2*(a+b)) = true := by
  rw [exact_anchor_order_counts]
  decide

def effective (t : Nat) (r : Bool) (i : Nat) : Nat × Nat :=
  let bounds := (allocations t r).map fun x => x[i]!
  (bounds.foldl min 3, (bounds.foldl max 0)+1)

def compatible (both : Bool) (t u : Nat) : Bool :=
  !((List.range (size t)).any fun i =>
    (List.range (size u)).any fun j =>
      (size t == 1 || size u == 1 || i == j) &&
      effective t false i == effective u false j &&
      (!both || effective t true i == effective u true j))

def types (both : Bool) : List Nat := (List.range 34).filter fun t =>
  !(allocations t false).isEmpty && (!both || !(allocations t true).isEmpty)

def maskFor (both : Bool) (t : Nat) : Nat :=
  ((types both).filter fun u => t < u && compatible both t u).foldl (fun a i => a + 2^i) 0

def table (both : Bool) : Array Nat := ((List.range 34).map (maskFor both)).toArray

def extend (lookup : Array Nat) : Nat → List Nat → Nat → List Nat → List (List Nat)
  | 0, _, s, p => if 13 ≤ s then [p.reverse] else []
  | _fuel+1, [], s, p => if 13 ≤ s then [p.reverse] else []
  | fuel+1, t::ts, s, p =>
    if s + ((t::ts).map size).sum < 13 then []
    else
      extend lookup fuel (ts.filter fun u => (lookup[t]!).testBit u) (s+size t) (t::p) ++
      extend lookup fuel ts s p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem exact_high_type_sets : extend (table true) 34 (types true) 0 [] = highTypes := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem no_high_ordered_type_set : extend (table false) 34 (types false) 0 [] = [] := by
  decide

#print axioms no_high_ordered_type_set
#print axioms exact_high_type_sets
#print axioms exact_anchor_order_counts
#print axioms each_balanced
end Integrity4TwoAnchorHigh
