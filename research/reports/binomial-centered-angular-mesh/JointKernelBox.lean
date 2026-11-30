namespace AgrawalIV1.JointCover
open Real Set MeasureTheory JointTaylor

theorem kernel_scale_real : sqrt (2/π) ≤ (kernelScale:ℝ) := by
  have hp : (3141592653/10^9:ℝ) ≤ π := by linarith [Real.pi_gt_d20]
  apply (sqrt_le_iff).2
  unfold kernelScale
  push_cast
  refine ⟨by norm_num,?_⟩
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ)<3141592653/10^9)
    hp).trans (by norm_num)

theorem kernelPoly_nonneg {z : ℚ} (hz : 0 ≤ z) : 0 ≤ (kernelPoly z:ℝ) := by
  rw [kernelPoly_correct,cast_polynomialBound12,←integrate_trunc12]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  have hh := (angularQuartic_bounds ht.1 ht.2).1.trans (angularQuartic_le_angularPoly 8 ht.1 ht.2)
  have hz0 : 0 ≤ (z:ℝ) := by exact_mod_cast hz
  exact (exp_nonneg _).trans (exp_neg_le_even_trunc (mul_nonneg hz0 hh) (by decide))

theorem lRat_sound {l r : ℚ} {u : ℝ} (hl : 0 ≤ l) (hlu : (l:ℝ) ≤ u) (hur : u ≤ (r:ℝ)) :
    angularKernelIntegral u ≤ (lRat l r:ℝ) := by
  have hl0 : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  have hu : 0 ≤ u := hl0.trans hlu
  have hr0 : 0 ≤ (r:ℝ) := hu.trans hur
  have hc := angularKernelIntegral_le hu
  unfold lRat
  split_ifs
  · simpa [kernelCap] using hc
  · rw [Rat.cast_min,Rat.cast_mul,Rat.cast_mul]
    apply le_min
    · simpa [kernelCap] using hc
    · have he : (kernelPoly (l^2):ℝ) = realPolynomialBound12 ((l:ℝ)^2) := by
        rw [kernelPoly_correct,cast_polynomialBound12,Rat.cast_pow]
      have H := local_kernel_bound hl0 hlu hur
      rw [←he] at H
      exact H.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right kernel_scale_real hr0) (kernelPoly_nonneg (sq_nonneg _)))

#print axioms lRat_sound
end AgrawalIV1.JointCover
