import Mathlib

namespace FranklCoefficientFour

/-- The two-rank trace propagation uses only the half-frequency inequality
and the cap on containers of a rank-four or rank-five set. -/
theorem traceGrowthByThree {h b g t : ℝ} (ht : 0 < t)
    (hb : 0 ≤ b) (hg : g ≤ t/2)
    (hm : h*t ≤ h*g+b*(2*t-g)) : h ≤ 3*b := by
  have hpos : 0 < t-g := by linarith
  have hdiff : 0 ≤ b*(t-2*g) :=
    mul_nonneg hb (by linarith)
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  nlinarith

/-- Convert the second-moment lower coefficient with a common trace deficit. -/
theorem momentCoefficient {m d : ℝ} (hm : 3 ≤ m) (hd : 0 ≤ d)
    (hd' : d ≤ 1) :
    m*(m-2)*(1-4*d) ≤ m*(1-d)*(m*(1-d)-2) := by
  have hab : (m-2)*(1-3*d) ≤ m*(1-d)-2 := by
    have hh := mul_nonneg hd (show 0 ≤ 2*m-6 by linarith)
    nlinarith
  have he : 1-4*d ≤ (1-d)*(1-3*d) := by nlinarith [sq_nonneg d]
  have mnn : 0 ≤ m := by linarith
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg mnn (by linarith : 0 ≤ m-2))
  have h2 := mul_le_mul_of_nonneg_left hab (mul_nonneg mnn (by linarith : 0 ≤ 1-d))
  calc
    m*(m-2)*(1-4*d) ≤ (m*(m-2))*((1-d)*(1-3*d)) := h1
    _ = (m*(1-d))*((m-2)*(1-3*d)) := by ring
    _ ≤ _ := h2

theorem rankFourLargeContainerCap {n h b : ℝ}
    (hn : 40 ≤ n) (hh : h ≤ n/10+1) (hb : 0 ≤ b)
    (hbudget : b*(n/4-h) ≤ n) : b ≤ 8 := by
  have hac : n/8 ≤ n/4-h := by linarith
  have hb' := mul_le_mul_of_nonneg_left hac hb
  have hpos : 0 < n/8 := by linarith
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  linarith

#print axioms rankFourLargeContainerCap
#print axioms traceGrowthByThree
#print axioms momentCoefficient

end FranklCoefficientFour
