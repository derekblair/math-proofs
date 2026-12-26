import Mathlib

namespace TangentGrid

theorem mean_dominates {a b g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hg : 0 ≤ g)
    (he : g^2 = a*b) : g ≤ (a+b)/2 := by
  by_contra! h
  have h' : 0 ≤ a+b := add_nonneg ha hb
  have hsq : (a+b)^2 < (2*g)^2 := by
    have hlt : a+b < 2*g := by linarith
    exact pow_lt_pow_left₀ hlt h' (by decide)
  nlinarith [sq_nonneg (a-b)]

theorem low_endpoint {d a b : ℝ} (hd : 0 < d) (ha : a ≤ 1) (hb : b ≤ d^2*a) :
    (d*a+b/d)/2 ≤ d := by
  have hs : b/d ≤ d*a := (div_le_iff₀ hd).2 (by convert hb using 1; ring)
  have ht : d*a ≤ d := by simpa using mul_le_mul_of_nonneg_left ha hd.le
  linarith

theorem interior_ratio {u d g : ℝ} (hu : 1 ≤ u) (hd : 0 ≤ d)
    (hupper : u ≤ 1+d) (hg : 0 ≤ g) (hmax : g ≤ 1) :
    (u+u⁻¹)/2*g ≤ g+d := by
  have hi : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have hratio : (u+u⁻¹)/2 ≤ 1+d := by linarith
  have hmul := mul_le_mul_of_nonneg_right hratio hg
  have hdg : d*g ≤ d := by simpa using mul_le_mul_of_nonneg_left hmax hd
  nlinarith

/-- Combine two uniform transfer errors and empirical suboptimality. -/
theorem policy_regret {trueBest trueOut empBest empOut ε : ℝ}
    (h₁ : trueBest ≤ empBest + ε/4) (h₂ : empBest ≤ empOut + ε/2)
    (h₃ : empOut ≤ trueOut + ε/4) : trueBest - trueOut ≤ ε := by
  linarith

#print axioms policy_regret
#print axioms mean_dominates
#print axioms low_endpoint
#print axioms interior_ratio
end TangentGrid
