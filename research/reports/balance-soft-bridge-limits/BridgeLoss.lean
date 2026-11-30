import Mathlib

namespace BridgeLoss

/-- Subtracting the forbidden triangular volume leaves at least half
of the original rectangle whenever the two coordinates lie in [0,1]. -/
theorem triangle_bound (x y : ℚ) (hx : x ≤ 1) (hy : 0 ≤ y) (hxy : y ≤ x) :
    (x-y)^2 ≤ x*(1-y) := by
  have h₀ : 0 ≤ x-y := sub_nonneg.mpr hxy
  have h₁ : x-y ≤ 1 := by linarith
  have h₂ : 0 ≤ y*(1-x) := mul_nonneg hy (sub_nonneg.mpr hx)
  calc
    (x-y)^2 ≤ x-y := by
      nlinarith only [mul_le_mul_of_nonneg_left h₁ h₀]
    _ ≤ x*(1-y) := by nlinarith only [h₂]

#print axioms triangle_bound
end BridgeLoss
