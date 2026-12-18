import Lean
namespace DeterministicLandmarks
theorem child_mean (a b x y : Int) :
    (x+y)*a ≤ (a+b)*x ∨ (x+y)*b ≤ (a+b)*y := by
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  rw [Int.mul_comm x a, Int.mul_comm y a, Int.mul_comm x b, Int.mul_comm y b]
  by_cases h : a*y ≤ b*x
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
theorem two_rank_windows (l a r w : Int)
    (left : a-w ≤ l) (right : r ≤ a+w) : r-l ≤ 2*w := by omega
#print axioms child_mean
#print axioms two_rank_windows
end DeterministicLandmarks
