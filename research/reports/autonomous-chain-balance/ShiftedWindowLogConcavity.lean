import Lean
namespace ShiftedWindowLogConcavity

theorem min_midpoint (b c m : Int) :
    min b (c-1+m-1) + min b (c+1+m-1) ≤ 2 * min b (c+m-1) := by
  simp only [Int.min_def]
  split <;> split <;> split <;> omega

theorem max_midpoint (a c : Int) :
    2 * max a c ≤ max a (c-1) + max a (c+1) := by
  simp only [Int.max_def]
  split <;> split <;> split <;> omega

def intersectionLength (a b c m : Int) : Int :=
  min b (c+m-1) - max a c + 1

theorem intersection_midpoint (a b c m : Int) :
    intersectionLength a b (c-1) m + intersectionLength a b (c+1) m
      ≤ 2 * intersectionLength a b c m := by
  have h₁ := min_midpoint b c m
  have h₂ := max_midpoint a c
  unfold intersectionLength
  omega

theorem overlap_ratio_logconcave (L N R A B : Nat)
    (hA : 0 < A) (hB : 0 < B)
    (hα : A*R ≤ B*N) (hβ : B*L ≤ A*N) : L*R ≤ N*N := by
  have h := Nat.mul_le_mul hα hβ
  have h' : (A*B)*(L*R) ≤ (A*B)*(N*N) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_left h' (Nat.mul_pos hA hB)

#print axioms min_midpoint
#print axioms max_midpoint
#print axioms intersection_midpoint
#print axioms overlap_ratio_logconcave
end ShiftedWindowLogConcavity
