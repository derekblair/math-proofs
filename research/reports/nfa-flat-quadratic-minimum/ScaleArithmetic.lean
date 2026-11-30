import Mathlib

namespace ScaleArithmetic

theorem square_profile (s t : ℝ) : s^2 + t*s ≥ -(t^2)/4 := by
  nlinarith [sq_nonneg (s + t/2)]

theorem monotone_profile_step (s i l : ℝ) (hs : 0 ≤ s) :
    s^2 + i*s ≥ l*s - (max (l-i) 0)^2/4 := by
  by_cases h : 0 ≤ l-i
  · rw [max_eq_left h]
    nlinarith [square_profile s (i-l)]
  · rw [max_eq_right (le_of_not_ge h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hs, sq_nonneg s]

theorem four_thirds_balance (N K T : ℝ) (hK : 0 < K)
    (hT : 0 ≤ T) (h : T^3 = N^2) :
    T^2 ≤ K^2 + N^2/K := by
  by_cases hk : T ≤ K
  · have H := mul_nonneg (sub_nonneg.mpr hk) (add_nonneg hK.le hT)
    have D : 0 ≤ N^2/K := div_nonneg (sq_nonneg _) hK.le
    nlinarith
  · have hk' : K ≤ T := le_of_not_ge hk
    have H : T^2 ≤ N^2/K := by
      apply (le_div_iff₀ hK).mpr
      calc
        T^2*K ≤ T^2*T := mul_le_mul_of_nonneg_left hk' (sq_nonneg T)
        _ = N^2 := by linear_combination h
    nlinarith [sq_nonneg K]

#print axioms square_profile
#print axioms monotone_profile_step
#print axioms four_thirds_balance
end ScaleArithmetic
