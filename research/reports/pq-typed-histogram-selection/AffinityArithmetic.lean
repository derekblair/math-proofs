import Mathlib

namespace AffinityArithmetic
open Finset

/-- Supporting line for the affinity summand on a positive block. -/
theorem sqrt_tangent_scaled (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*Real.sqrt x*(Real.sqrt y-Real.sqrt x) ≤ y-x := by
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
    sq_nonneg (Real.sqrt y-Real.sqrt x)]

/-- The exact minimum of a separable signed sum includes its whole
nonpositive prefix (zero coefficients do not affect the choice). -/
theorem nonpositive_minimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (T : Finset ι) :
    (∑ i ∈ univ.filter (fun i => c i ≤ 0), c i) ≤ ∑ i ∈ T, c i := by
  calc
    _ = ∑ i : ι, if c i≤0 then c i else 0 := by rw [Finset.sum_filter]
    _ ≤ ∑ i : ι, if i∈T then c i else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hc : c i≤0
      · simp only [hc, ite_true]
        by_cases ht : i∈T
        · simp [ht]
        · simpa only [ht, ite_false] using hc
      · simp only [hc, ite_false]
        by_cases ht : i∈T
        · simpa only [ht, ite_true] using (le_of_lt (lt_of_not_ge hc))
        · simp [ht]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem chord_endpoint_tie (ra rb ua ub : ℚ) (h : ub ≠ ua) :
    ra-((rb-ra)/(ub-ua))*ua = rb-((rb-ra)/(ub-ua))*ub := by
  field_simp [sub_ne_zero.mpr h]; ring

#print axioms sqrt_tangent_scaled
#print axioms nonpositive_minimizer
#print axioms chord_endpoint_tie
end AffinityArithmetic
