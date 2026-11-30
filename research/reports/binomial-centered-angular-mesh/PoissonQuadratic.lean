namespace AgrawalIV1
open Real Set

/-- A quadratic lower bound using a common upper bound on both Poisson arguments. -/
theorem poissonDev_ge_quadratic {y m N : ℝ} (hy : 0 ≤ y) (hm : 0 < m)
    (hyN : y ≤ N) (hmN : m ≤ N) :
    (y-m)^2/(2*N) ≤ poissonDev y m := by
  have hN := hm.trans_le hmN
  let f := fun t : ℝ => poissonDev t m-(t-m)^2/(2*N)
  have hf : Continuous f := by
    have hfEq : f = fun t : ℝ =>
        t*log t-t*log m-t+m-(t-m)^2/(2*N) := by
      funext t
      unfold f poissonDev
      rw [mul_log_div_split t m hm]
    rw [hfEq]
    have h := Real.continuous_mul_log
    fun_prop
  have hder (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (log (t/m)-(t-m)/N) t := by
    have h' := (((((Real.hasDerivAt_mul_log ht.ne').sub ((hasDerivAt_id t).mul_const (log m))).sub
       (hasDerivAt_id t)).add_const m).sub ((((hasDerivAt_id t).sub_const m).pow 2).div_const (2*N)))
    have he : log (t/m)-(t-m)/N =
        log t + 1 - 1*log m - 1 - (2*(id t-m)^(2-1)*1)/(2*N) := by
      rw [Real.log_div ht.ne' hm.ne']
      simp [id_eq]
      ring
    rw [he]
    convert h' using 1
    · funext u
      unfold f poissonDev
      simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
      rw [mul_log_div_split u m hm]
  have hL (t : ℝ) (ht : 0 < t) (htm : t ≤ m) :
      log (t/m)-(t-m)/N ≤ 0 := by
    have H := Real.log_le_sub_one_of_pos (div_pos ht hm)
    have h₁ : t/m-1=(t-m)/m := by field_simp [hm.ne']
    rw [h₁] at H
    have h₂ : (t-m)/m ≤ (t-m)/N := by
      have h := div_le_div_of_nonneg_left (sub_nonneg.2 htm) hm hmN
      linarith only [h,show (m-t)/m=-( (t-m)/m) by ring,
        show (m-t)/N=-((t-m)/N) by ring]
    linarith only [H,h₂]
  have hR (t : ℝ) (htm : m ≤ t) (htN : t ≤ N) :
      0 ≤ log (t/m)-(t-m)/N := by
    have ht := hm.trans_le htm
    have H := Real.log_le_sub_one_of_pos (div_pos hm ht)
    rw [show log (m/t)=-log (t/m) by
      rw [Real.log_div hm.ne' ht.ne',Real.log_div ht.ne' hm.ne']; ring] at H
    have h₁ : m/t-1= -( (t-m)/t) := by field_simp [ht.ne']; ring
    rw [h₁] at H
    have h₂ := div_le_div_of_nonneg_left (sub_nonneg.2 htm) ht htN
    linarith only [H,h₂]
  have h0 : f m=0 := by
    unfold f poissonDev
    simp [hm.ne']
  have H : f m ≤ f y := by
    by_cases h : y ≤ m
    · have hh : AntitoneOn f (Icc 0 m) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuousOn
        · rw [interior_Icc]
          exact fun t ht => (hder t ht.1).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          rw [(hder t ht.1).deriv]
          exact hL t ht.1 ht.2.le
      exact hh ⟨hy,h⟩ ⟨hm.le,le_rfl⟩ h
    · have hy' : m ≤ y := le_of_not_ge h
      have hh : MonotoneOn f (Icc m N) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuousOn
        · rw [interior_Icc]
          exact fun t ht => (hder t (hm.trans ht.1)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          rw [(hder t (hm.trans ht.1)).deriv]
          exact hR t ht.1.le ht.2.le
      exact hh ⟨le_rfl,hmN⟩ ⟨hy',hyN⟩ hy'
  rwa [h0,show f y=poissonDev y m-(y-m)^2/(2*N) from rfl,sub_nonneg] at H

#print axioms poissonDev_ge_quadratic
end AgrawalIV1
