import Std
namespace Slot
theorem shepp_identity (n x y j : Int) :
    n * (9*j+4*n-6*(x+y)) = (3*x-2*n)*(3*y-2*n) + 9*(j*n-x*y) := by
  grind
theorem shepp_slack (n x y j : Int) (hn : 0 < n) (hx : 0 ≤ 3*x-2*n)
    (hy : 0 ≤ 3*y-2*n) (hj : 0 ≤ j*n-x*y) :
    0 ≤ 9*j+4*n-6*(x+y) := by
  have hm := Int.mul_nonneg hx hy
  have hh := shepp_identity n x y j
  have hz : 0 ≤ n*(9*j+4*n-6*(x+y)) := by omega
  exact Int.nonneg_of_mul_nonneg_right hz hn
theorem histogram_obstruction (s t : Int) :
    (14*s+2*t)*(30*s+2*t)-(20*s+2*t)*(24*s+2*t) = -60*s*s := by
  grind
#print axioms shepp_identity
#print axioms shepp_slack
#print axioms histogram_obstruction
theorem conditional_ratio_split (A B C D num den : Int)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hn : 0 ≤ num) (hden : 0 < den)
    (hTP : B*C ≤ A*D) : den*B ≤ num*A ∨ num*C ≤ den*D := by
  by_cases h : den*B ≤ num*A
  · exact Or.inl h
  · apply Or.inr
    by_cases h' : num*C ≤ den*D
    · exact h'
    exfalso
    have hc : 0 < C := by
      by_cases hC : 0 < C
      · exact hC
      have h1 := Int.mul_nonpos_of_nonneg_of_nonpos hn (show C ≤ 0 by omega)
      have h2 := Int.mul_nonneg (show 0 ≤ den by omega) hd
      omega
    have h1 := Int.mul_lt_mul_of_pos_right (show num*A < den*B by omega) hc
    have h2 := Int.mul_le_mul_of_nonneg_left (show den*D ≤ num*C by omega) ha
    have h3 := Int.mul_le_mul_of_nonneg_left hTP (show 0 ≤ den by omega)
    grind
#print axioms conditional_ratio_split
theorem rectangular_association (A B C D : Int)
    (h : (C+D)*(B+D) ≤ D*(A+B+C+D)) : B*C ≤ A*D := by grind
theorem decimal_cutoff (n p s : Int)
    (hs : 0 ≤ s) (h : 0 < 1000000000*p - 252500000*n - s) :
    101*n < 400*p := by omega
#print axioms rectangular_association
#print axioms decimal_cutoff
end Slot
