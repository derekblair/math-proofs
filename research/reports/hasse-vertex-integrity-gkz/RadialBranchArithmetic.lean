import Mathlib

open scoped BigOperators

namespace RadialBranchArithmetic

/-- A translation of a degree-N homogeneous form cannot contribute to a
*specified* degree-N exponent from any other exponent of the original form:
coordinatewise domination with equal total degree forces equality. -/
theorem same_degree_top {ι : Type*} [Fintype ι] (a b : ι → ℕ)
    (h : ∀ i, b i ≤ a i)
    (tot : ∑ i, a i = ∑ i, b i) :
    a = b := by
  classical
  have aux : (∑ i, (a i - b i)) = 0 := by
    have sums : (∑ i, (a i-b i)) + (∑ i, b i) = ∑ i, a i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel (h i)
    omega
  funext i
  have z : a i - b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp aux
    i (Finset.mem_univ _)
  have hi := h i
  omega

/-- Every Taylor correction of multiplicity at least two has strictly
higher t-order than the common exponent stripped from the first two terms. -/
theorem higher_radial_term (r k e : ℕ) (h : 2 ≤ k) :
    2*r+1 < (r+1)*k+e := by
  have hmul := Nat.mul_le_mul_left (r+1) h
  omega

/-- Index bookkeeping for the radial and Furstenberg coefficient shifts. -/
theorem shifted_index (r n : ℕ) (hn : r < n) : (n-r-1)+(r+1)=n := by omega

#print axioms same_degree_top
#print axioms higher_radial_term
#print axioms shifted_index
end RadialBranchArithmetic
