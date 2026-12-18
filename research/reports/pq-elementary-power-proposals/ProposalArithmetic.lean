import Mathlib

namespace ProposalArithmetic

theorem large_ratio_accept (r : ℝ) (hr : 1 ≤ r) :
    (1/2:ℝ) ≤ r/(1+r) := by
  have hp : 0 < 1+r := by linarith
  apply (le_div_iff₀ hp).2
  linarith

theorem small_ratio_accept (r : ℝ) (h₀ : 0 < r) (h₁ : r ≤ 1) :
    (1/2:ℝ) ≤ 1/(1+r) := by
  have hp : 0 < 1+r := by linarith
  apply (le_div_iff₀ hp).2
  linarith

/-- Pairing the two points around the midpoint bounds the mean of
an increasing proposal below by the midpoint. This is the integrand step. -/
theorem mirrored_mean (x L a b : ℝ) (hx : x ≤ L/2) (hab : a ≤ b) :
    0 ≤ (x-L/2)*a+((L-x)-L/2)*b := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hab)
  nlinarith

#print axioms large_ratio_accept
#print axioms small_ratio_accept
#print axioms mirrored_mean
end ProposalArithmetic
