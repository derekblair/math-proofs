import Mathlib

namespace BranchArithmetic

/-- The maximum-index weight cancels conditioning on inclusion. -/
theorem maximum_branch (μ p k : ℚ) (hp : p ≠ 0) :
    (p/k)*(μ/p) = μ/k := by
  by_cases hk : k = 0
  · simp [hk]
  · field_simp

/-- A polynomial conditional covariance inequality is enough to compare
two successive inclusion marginals. -/
theorem conditioned_cap (t sj si sij : ℚ) (ht : 0 < t)
    (hj : 0 < sj) (h : sij*t ≤ si*sj) :
    sij/sj ≤ si/t := by
  exact (div_le_div_iff₀ hj ht).2 h

theorem correlated_two_pairs : (1:ℚ)/2 > (1/2)*(1/2) ∧
    (7/10:ℚ)^2 ≤ 1/2 ∧ 1 - (1-(3/10:ℚ)^2)^2 < 1/4 := by
  norm_num

theorem envelope_not_necessary :
    (3/5:ℚ)*(1/2) ≤ 1/3 ∧ (4/5:ℚ)*(41/50) ≤ 2/3 ∧
    (3/5:ℚ)^2 > 1/3 ∧ (41/50:ℚ)^2 > 2/3 := by
  norm_num

#print axioms maximum_branch
#print axioms conditioned_cap
#print axioms correlated_two_pairs
#print axioms envelope_not_necessary
end BranchArithmetic
