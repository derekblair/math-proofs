import Mathlib

namespace SequentialArithmetic
open Finset

/-- Two nonnegative geometric means combine superadditively. -/
theorem geom_superadd (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a*b) + Real.sqrt (c*d) ≤ Real.sqrt ((a+c)*(b+d)) := by
  have hroot : Real.sqrt (a*b) * Real.sqrt (c*d) =
      Real.sqrt (a*d) * Real.sqrt (c*b) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hb), ← Real.sqrt_mul (mul_nonneg ha hd)]
    congr 1
    ring
  have hsq : (Real.sqrt (a*b) + Real.sqrt (c*d))^2
      ≤ (Real.sqrt ((a+c)*(b+d)))^2 := by
    have H := sq_nonneg (Real.sqrt (a*d) - Real.sqrt (c*b))
    rw [Real.sq_sqrt (mul_nonneg (add_nonneg ha hc) (add_nonneg hb hd))]
    nlinarith only [H, hroot, Real.sq_sqrt (mul_nonneg ha hb),
      Real.sq_sqrt (mul_nonneg hc hd), Real.sq_sqrt (mul_nonneg ha hd),
      Real.sq_sqrt (mul_nonneg hc hb)]
  have hp := add_nonneg (Real.sqrt_nonneg (a*b)) (Real.sqrt_nonneg (c*d))
  have hq := Real.sqrt_nonneg ((a+c)*(b+d))
  exact (sq_le_sq₀ hp hq).mp hsq

theorem branch_superadd {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, ∑ j ∈ s, Real.sqrt (a i * a j)) +
    (∑ i ∈ s, ∑ j ∈ s, Real.sqrt (b i * b j)) ≤
    (∑ i ∈ s, ∑ j ∈ s, Real.sqrt ((a i + b i) * (a j + b j))) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j hj => geom_superadd (a i) (a j) (b i) (b j)
    (ha i hi) (ha j hj) (hb i hi) (hb j hj))

#print axioms geom_superadd
#print axioms branch_superadd
end SequentialArithmetic

namespace SequentialArithmetic

/-- The square-root affinity objective is bounded by its tangent at
    each positive coordinate of the optimizer. -/
theorem sqrt_tangent (u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) :
    Real.sqrt v - Real.sqrt u ≤ (v-u)/(2*Real.sqrt u) := by
  have hpos : 0 < 2 * Real.sqrt u := by positivity
  apply (le_div_iff₀ hpos).2
  have hsq := sq_nonneg (Real.sqrt v - Real.sqrt u)
  nlinarith only [hsq, Real.sq_sqrt hu.le, Real.sq_sqrt hv]

#print axioms sqrt_tangent
end SequentialArithmetic
