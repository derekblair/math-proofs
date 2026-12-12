import Mathlib

namespace ClassicalFrontierArithmetic

/- Given fixed other coordinates, each exposed-set score is affine in
   this coordinate. A maximum of those affine scores is bounded by the
   chord through that maximum's two endpoint values. -/
theorem affine_score_below_chord (a b l h t L H : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : a*l+b ≤ L) (hh : a*h+b ≤ H) :
    a*((1-t)*l+t*h)+b ≤ (1-t)*L+t*H := by
  have h₁ := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1-t)
  have h₂ := mul_le_mul_of_nonneg_left hh ht0
  nlinarith

#print axioms affine_score_below_chord
end ClassicalFrontierArithmetic
