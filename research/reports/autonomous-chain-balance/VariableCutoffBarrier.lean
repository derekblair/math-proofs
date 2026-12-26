import Std

namespace VariableCutoffBarrier

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun w =>
      (List.range (w.length + 1)).map fun i => w.take i ++ [x] ++ w.drop i

def rank (w : List Nat) (x : Nat) : Nat := w.idxOf x

def good (w : List Nat) : Bool :=
  rank w 0 < rank w 1 && rank w 0 < rank w 2 &&
  rank w 1 < rank w 4 && rank w 3 < rank w 4

def count (u v : Nat) (conditional : Bool) : Nat :=
  ((perms [0,1,2,3,4]).filter fun w =>
    good w && (!conditional || rank w 1 == 2) &&
      rank w 1 - rank w 0 == u &&
      rank w 4 - rank w 1 == v).length

theorem conditional_counts :
    count 1 1 true = 1 ∧ count 1 2 true = 1 ∧
    count 2 1 true = 1 ∧ count 2 2 true = 2 := by decide

theorem unconditional_counts :
    count 1 1 false = 1 ∧ count 1 2 false = 2 ∧
    count 2 1 false = 2 ∧ count 2 2 false = 2 := by decide

theorem conditional_obstruction :
  count 1 1 true * count 2 2 true >
  count 1 2 true * count 2 1 true := by decide

theorem family_obstruction (h u : Nat) (hp : 0 < h) :
  h * (h * u) < h * (h * (u + 1)) := by
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self u) hp) hp

#print axioms conditional_counts
#print axioms unconditional_counts
#print axioms conditional_obstruction
#print axioms family_obstruction

end VariableCutoffBarrier
