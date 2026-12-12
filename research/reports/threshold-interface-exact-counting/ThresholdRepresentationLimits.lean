import Lean
namespace ThresholdRepresentationLimits

theorem true_coordinate_gap (x y b : Int) (hx : x ≤ b) (hy : b ≤ y) :
    0 ≤ b-x ∧ 0 ≤ y-b ∧ 1+(y-x) = 1+(b-x)+(y-b) := by
  exact ⟨by omega, by omega, by omega⟩

theorem false_coordinate_gap (x y b : Int) (hx : b ≤ x) (hy : y < b) :
    0 ≤ x-b ∧ 0 ≤ b-1-y ∧ 1+(x-y) = 2+(x-b)+(b-1-y) := by
  exact ⟨by omega, by omega, by omega⟩

def rejectCount : List Bool → Nat
  | [] => 0
  | false::ts => 1+rejectCount ts
  | true::ts => rejectCount ts

theorem reject_append (a b : List Bool) :
    rejectCount (a++b) = rejectCount a + rejectCount b := by
  induction a with
  | nil => simp [rejectCount]
  | cons x xs h =>
    cases x <;> simp [rejectCount,h]
    omega

theorem reject_zero : (a : List Bool) → (rejectCount a = 0 ↔ a.all id = true)
  | [] => by simp [rejectCount]
  | x::xs => by cases x <;> simp [rejectCount,reject_zero xs]

theorem conjunction_reduction (clauses goodCoordinates : List Bool) :
    rejectCount (clauses++goodCoordinates) = 0 ↔
      clauses.all id = true ∧ goodCoordinates.all id = true := by
  rw [reject_append,Nat.add_eq_zero_iff,reject_zero,reject_zero]

#print axioms true_coordinate_gap
#print axioms false_coordinate_gap
#print axioms conjunction_reduction
end ThresholdRepresentationLimits
