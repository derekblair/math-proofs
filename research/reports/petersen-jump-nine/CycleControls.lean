import Lean

/-! Explicit spanning cycle controls for the standard generalized Petersen graph GP(n,9).
Vertex u_i is encoded as 2*i and v_i as 2*i+1. -/
namespace PetersenNineCycles

def cyclicEdge (n jump i j : Nat) : Prop :=
  (i+jump)%n = j ∨ (j+jump)%n = i

instance cyclicEdgeDecidable (n jump i j : Nat) : Decidable (cyclicEdge n jump i j) :=
  inferInstanceAs (Decidable ((i+jump)%n = j ∨ (j+jump)%n = i))

def adjacent (n x y : Nat) : Prop :=
  (x / 2 = y / 2 ∧ x % 2 ≠ y % 2) ∨
  (x % 2 = 0 ∧ y % 2 = 0 ∧ cyclicEdge n 1 (x / 2) (y / 2)) ∨
  (x % 2 = 1 ∧ y % 2 = 1 ∧ cyclicEdge n 9 (x / 2) (y / 2))

instance adjacentDecidable (n x y : Nat) : Decidable (adjacent n x y) := by
  unfold adjacent
  infer_instance

def spansCycle (n : Nat) (cycle : List Nat) : Bool :=
  cycle.length == 2*n &&
  cycle.all (· < 2*n) &&
  cycle.eraseDups.length == cycle.length &&
  (cycle.zip (cycle.drop 1 ++ cycle.take 1)).all (fun (x,y) => decide (adjacent n x y))

def cycle19 : List Nat := [0, 2, 4, 5, 25, 7, 6, 8, 10, 11, 31, 13, 12, 14, 15, 33, 32, 30, 28, 29, 9, 27, 26, 24, 22, 23, 3, 21, 20, 18, 16, 17, 35, 34, 36, 37, 19, 1]

theorem spans19 : spansCycle 19 cycle19 = true := by decide +kernel

#print axioms spans19

def cycle20 : List Nat := [0, 2, 3, 25, 7, 6, 4, 5, 23, 22, 24, 26, 27, 9, 8, 10, 11, 29, 28, 30, 31, 13, 12, 14, 15, 33, 32, 34, 35, 17, 16, 18, 20, 21, 39, 38, 36, 37, 19, 1]

theorem spans20 : spansCycle 20 cycle20 = true := by decide +kernel

#print axioms spans20

def cycle21 : List Nat := [0, 40, 41, 23, 5, 29, 11, 10, 8, 9, 27, 26, 28, 30, 31, 13, 12, 14, 15, 33, 32, 34, 35, 17, 16, 18, 20, 22, 24, 25, 7, 6, 4, 2, 3, 21, 39, 38, 36, 37, 19, 1]

theorem spans21 : spansCycle 21 cycle21 = true := by decide +kernel

#print axioms spans21

def cycle23 : List Nat := [0, 44, 45, 27, 9, 8, 10, 11, 29, 28, 26, 24, 22, 20, 18, 16, 17, 35, 34, 32, 30, 31, 13, 12, 14, 15, 33, 5, 23, 41, 40, 42, 43, 25, 7, 6, 4, 2, 3, 21, 39, 38, 36, 37, 19, 1]

theorem spans23 : spansCycle 23 cycle23 = true := by decide +kernel

#print axioms spans23

end PetersenNineCycles
