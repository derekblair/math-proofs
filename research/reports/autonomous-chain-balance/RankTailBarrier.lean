import Lean

namespace RankTailBarrier

def w : List (Nat × Nat × Nat) :=
  [(4,1,1),(2,2,2),(2,3,2),(2,1,2),(3,4,2)]

def sumK (w : List (Nat × Nat × Nat)) : Nat :=
  (w.map fun (k,_,c) => k*c).sum

def sumL (w : List (Nat × Nat × Nat)) : Nat :=
  (w.map fun (k,j,c) => (k-j)*c).sum

def tailK (w : List (Nat × Nat × Nat)) (i : Nat) : Nat :=
  (w.map fun (k,_,c) => (k-i)*c).sum

def tailL (w : List (Nat × Nat × Nat)) (i : Nat) : Nat :=
  (w.map fun (k,j,c) => (k-j-i)*c).sum

def gap (w : List (Nat × Nat × Nat)) (i : Nat) : Int :=
  (sumL w : Int) * (tailK w i : Int) -
    (sumK w : Int) * (tailL w i : Int)

theorem forward_coefficients :
    (List.range 6).map (gap w) = [0,21,-2,5,0,0] := by decide

theorem reverse_coefficients :
    (List.range 6).map (gap (w.map fun (k,j,c) => (j,k,c))) =
      [0,48,24,8,0,0] := by decide

theorem discrete_failure : gap w 2 < 0 := by decide

theorem first_hit_support :
    w.all (fun (k,j,c) => 0 < k && k < 5 && 0 < j && j < 5 && 0 < c) = true := by decide

private theorem sqNonneg (z : Int) : 0 ≤ z*z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem homogeneous_quadratic_nonneg (x y : Int) :
    0 ≤ 105*(x*x) - 20*(x*y) + 50*(y*y) := by
  have h : 0 ≤ (x-y)*(x-y) := sqNonneg _
  have hx : 0 ≤ x*x := sqNonneg _
  have hy : 0 ≤ y*y := sqNonneg _
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm y x] at h
  omega

#print axioms forward_coefficients
#print axioms reverse_coefficients
#print axioms discrete_failure
#print axioms homogeneous_quadratic_nonneg
end RankTailBarrier
