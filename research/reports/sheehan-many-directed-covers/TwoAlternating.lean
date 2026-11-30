import Lean

namespace SheehanTwoAlternating

def orbit (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, j => j :: orbit f k (f j)

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, j => j
  | k+1, j => iterate f k (f j)

def covers (xs ys : List Nat) : Bool :=
  xs.all (fun j => ys.contains j) && ys.all (fun j => xs.contains j)

def full (f : Nat → Nat) : Bool :=
  covers (List.range 10) (orbit f 10 0) && iterate f 10 0 == 0

def h (j : Nat) : Nat := (j+1)%10

def f (a b c : Bool) (j : Nat) : Nat :=
  if [0,2,4].contains j then
    if a then [2,0,4,0,0,0,0,0,0,0][j]! else [4,0,0,0,2,0,0,0,0,0][j]!
  else if [1,3,7].contains j then
    if b then [0,3,0,7,0,0,0,1,0,0][j]! else [0,7,0,1,0,0,0,3,0,0][j]!
  else
    if c then [0,0,0,0,0,8,9,0,6,5][j]! else [0,0,0,0,0,9,8,0,5,6][j]!

def tau (a b c : Bool) (j : Nat) : Nat := f (!a) (!b) (!c) (h j)

def first (t : Nat → Nat) (j : Nat) : Bool := (orbit t 10 0).contains j

def two (t : Nat → Nat) : Bool :=
  let rest := (List.range 10).filter (fun j => !(first t j))
  !(rest.isEmpty) && covers rest (orbit t 10 rest[0]!)

def switched (a b c pick : Bool) (j : Nat) : Nat :=
  if first (tau a b c) j == pick then f a b c j else h j

def alternate (j : Nat) : Nat := [1,2,3,4,5,8,9,6,7,0][j]!

def adj (i j : Nat) : Bool :=
  (h i == j || h j == i) || (f true true true i == j || f true true true j == i)

theorem all_handed_two (a b c : Bool) : two (tau a b c) = true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem no_proper_switch_hamilton (a b c choose : Bool) :
    full (switched a b c choose) = false := by
  cases a <;> cases b <;> cases c <;> cases choose <;> decide +kernel

theorem alternate_spans : full alternate = true := by decide +kernel

theorem alternate_uses_graph :
    (List.range 10).all (fun j => adj j (alternate j)) = true := by decide +kernel

#print axioms all_handed_two
#print axioms no_proper_switch_hamilton
#print axioms alternate_spans
#print axioms alternate_uses_graph

def edgeList : List (Nat × Nat) :=
  (List.range 10).flatMap fun i => [(i,h i),(i,f true true true i)]

def cutSize (mask : Nat) : Nat :=
  (edgeList.filter (fun (i,j) => mask.testBit i != mask.testBit j)).length

theorem quartic :
    (List.range 10).all (fun i =>
      ((List.range 10).filter (fun j => adj i j)).length == 4) = true := by
  decide +kernel

theorem cut_sweep :
    (List.range 1022).all (fun k => decide (4 ≤ cutSize (k+1))) = true := by
  decide +kernel

theorem base_cut (m : Nat) (h0 : 0 < m) (h1 : m < 1023) : 4 ≤ cutSize m := by
  have z := List.all_eq_true.mp cut_sweep (m-1) (List.mem_range.mpr (by omega))
  have e : m-1+1=m := by omega
  rw [e] at z
  exact of_decide_eq_true z

#print axioms quartic
#print axioms base_cut

end SheehanTwoAlternating
