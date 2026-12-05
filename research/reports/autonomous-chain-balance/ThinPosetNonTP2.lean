set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace ThinPosetNonTP2

def n : Nat := 14
def vs : List Nat := List.range n
def P : List Nat := [0,1,0,5,3,15,15,31,63,127,255,511,1023,2047]
def pred (i : Nat) : Nat := P[i]?.getD 0
def bit (i : Nat) : Nat := 1 <<< i

def count (used remaining : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => if remaining == 0 then 1 else 0
  | k+1 =>
    if remaining == 0 then 1 else
      vs.foldl (fun sum i =>
        if remaining.testBit i && ((pred i &&& used) == pred i) then
          sum + count (used + bit i) (remaining - bit i) k
        else sum) 0

def H : List Nat := [31,47,79]
def J : List Nat := [8191,12287,14335]
def M : List (List Nat) := H.map (fun x => J.map (fun y => count x (y-x) 8))
def isIdeal (s : Nat) : Bool := vs.all fun i =>
  !s.testBit i || ((pred i &&& s) == pred i)
def size (s : Nat) : Nat := (vs.filter s.testBit).length
def antidegree (i : Nat) :=
  (vs.filter (fun j => i != j && !(pred (max i j)).testBit (min i j))).length

theorem relation_checked :
    vs.all (fun i => (pred i < bit i) && vs.all (fun j =>
      !(pred i).testBit j || ((pred j &&& pred i) == pred j))) = true := by decide

theorem maximum_incomparability_at_most_four : vs.all (fun i => antidegree i <= 4) = true := by decide

theorem ideals_checked :
    (H.all fun a => isIdeal a && (size a == 5) && J.all (fun b => (a &&& b) == a)) &&
    (J.all fun b => isIdeal b && (size b == 13)) := by decide

theorem transfer_counts_checked :
    M = [[268,181,139],[181,119,92],[139,92,74]] := by decide

theorem incompatible_betweennesses :
    268*92 < 139*181 ∧ 139*119 < 181*92 ∧
    139*139 < 74*268 ∧ 268*92 < 181*139 := by decide

#print axioms relation_checked
#print axioms maximum_incomparability_at_most_four
#print axioms ideals_checked
#print axioms transfer_counts_checked
#print axioms incompatible_betweennesses

end ThinPosetNonTP2
