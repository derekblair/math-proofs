namespace AgrawalIV1

open Real Set MeasureTheory intervalIntegral BigOperators

private theorem angularQuartic_ge_gaussian {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    (3/2)*t^2 ≤ angularQuartic t := by
  exact (show (3/2)*t^2 ≤ (2-t)*t^2 from
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
    (cubic_le_angular_quartic ht (by linarith))

private theorem angularQuartic_ge_tail {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    3/8 ≤ angularQuartic t := by
  have h := angularQuartic_monotone
    (show (1/2:ℝ) ∈ Icc 0 1 by norm_num) (show t ∈ Icc 0 1 from ⟨by linarith,ht'⟩) ht
  have hh : (3/8:ℝ) ≤ angularQuartic (1/2) := by norm_num [angularQuartic]
  exact hh.trans h

private theorem scaled_exp_tail_le {u : ℝ} (hu : 5 ≤ u) :
    u*exp (-(3*u^2/8)) ≤ 5*exp (-(75/8)) := by
  have hD (x : ℝ) : HasDerivAt (fun t : ℝ => t*exp (-(3*t^2/8)))
      ((1-3*x^2/4)*exp (-(3*x^2/8))) x := by
    have h := hasDerivAt_id x
    convert h.mul (((((h.pow 2).const_mul 3).div_const 8).neg).exp) using 1
    · rfl
    · simp [id_eq]
      ring
  have hm := interval_anti_of_derivative_nonpos (a:=5) (b:=u)
    (fun x _ => hD x) (by
      intro x hx
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_nonneg _)
      have h : (5:ℝ)^2 ≤ x^2 := pow_le_pow_left₀ (by norm_num) hx.1 2
      linarith)
  have H := hm (show (5:ℝ) ∈ Icc 5 u from ⟨le_rfl,hu⟩)
    (show u ∈ Icc 5 u from ⟨hu,le_rfl⟩) hu
  norm_num at H
  exact H

private theorem angular_tail_constants :
    1/sqrt (3:ℝ)+(2:ℝ)*exp (-(75/8)) ≤ 29/50 := by
  have h3 : sqrt (3:ℝ) > 0 := by positivity
  have hg : 1/sqrt (3:ℝ) ≤ (289/500:ℝ) := by
    have hS : (500/289:ℝ) ≤ sqrt (3:ℝ) := by
      have h := sqrt_le_sqrt (show ((500/289:ℝ)^2) ≤ 3 by norm_num)
      rwa [sqrt_sq (by norm_num : 0 ≤ (500/289:ℝ))] at h
    exact (div_le_iff₀ h3).2 (by linarith)
  have hE : (1000:ℝ) ≤ exp (75/8) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 75/8) 17
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have he : exp (-(75/8:ℝ)) ≤ 1/1000 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) hE
  linarith only [hg,he]

/-- Upper bound for the analytic tail u≥5, with no finite-interval guard. -/
theorem angularQuarticIntegral_tail {u : ℝ} (hu : 5 ≤ u) :
    sqrt (2/π)*u*(∫ t in (0:ℝ)..1, exp (-(u^2*angularQuartic t))) ≤ 29/50 := by
  let f : ℝ → ℝ := fun t => exp (-(u^2*angularQuartic t))
  let c := (3/2)*u^2
  let S := sqrt (2/π)
  have hu0 : 0 < u := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hcontinuous : Continuous f := by dsimp [f,angularQuartic]; fun_prop
  have hfirst : (∫ t in (0:ℝ)..(1/2), f t) ≤ sqrt (π/c)/2 := by
    have hle : (∫ t in (0:ℝ)..(1/2), f t) ≤ ∫ t in (0:ℝ)..(1/2), exp (-c*t^2) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hcontinuous.intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => exp (-c*t^2)) by fun_prop).intervalIntegrable _ _)
      intro t ht
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (angularQuartic_ge_gaussian ht.1 ht.2) (sq_nonneg u)
      dsimp [f,c]
      nlinarith only [h]
    refine hle.trans ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2), ← integral_gaussian_Ioi]
    exact setIntegral_mono_set ((integrable_exp_neg_mul_sq hc).integrableOn)
      (Filter.Eventually.of_forall (fun t => exp_nonneg _))
      (Filter.Eventually.of_forall (fun _ ht => ht.1))
  have hsecond : (∫ t in (1/2:ℝ)..1, f t) ≤ (1/2)*exp (-(3*u^2/8)) := by
    have hle : (∫ t in (1/2:ℝ)..1, f t) ≤ ∫ _t in (1/2:ℝ)..1, exp (-(3*u^2/8)) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hcontinuous.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro t ht
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (angularQuartic_ge_tail ht.1 ht.2) (sq_nonneg u)
      nlinarith only [h]
    norm_num [intervalIntegral.integral_const,smul_eq_mul] at hle
    exact hle
  have hscale₁ : S*u*(sqrt (π/c)/2) = 1/sqrt 3 := by
    have hs : 0 ≤ 2/π := by positivity
    calc
      S*u*(sqrt (π/c)/2) = (sqrt (2/π)*sqrt (π/c))*u/2 := by dsimp [S]; ring
      _ = sqrt (2/c)*u/2 := by
        rw [← sqrt_mul hs,show (2/π)*(π/c)=2/c by field_simp [Real.pi_ne_zero]]
      _ = sqrt (4/3)/2 := by
        have he : (2/c)*u^2 = (4/3:ℝ) := by dsimp [c]; field_simp [hu0.ne'] <;> ring
        rw [← he, sqrt_mul (by positivity : 0 ≤ 2/c), sqrt_sq hu0.le]
      _ = _ := by
        rw [sqrt_div (by norm_num : (0:ℝ) ≤ 4),show sqrt (4:ℝ)=2 by norm_num]
        field_simp [show sqrt (3:ℝ)≠0 by positivity]
  have hS : S ≤ 4/5 := by
    have hπ : (25/8:ℝ) ≤ π := by linarith [pi_gt_d20]
    dsimp [S]
    have h := sqrt_le_sqrt (show 2/π ≤ (4/5:ℝ)^2 by
      apply (div_le_iff₀ pi_pos).2
      linarith)
    rwa [sqrt_sq (by norm_num : (0:ℝ) ≤ 4/5)] at h
  have hscale₂ : S*u*((1/2)*exp (-(3*u^2/8))) ≤ 2*exp (-(75/8)) := by
    have h := mul_le_mul_of_nonneg_left (scaled_exp_tail_le hu) (show 0 ≤ S/2 by positivity)
    have h' := mul_le_mul_of_nonneg_right hS (show 0 ≤ (5/2)*exp (-(75/8:ℝ)) by positivity)
    nlinarith only [h,h']
  have hsplit := integral_add_adjacent_intervals (μ:=volume)
    (hcontinuous.intervalIntegrable (0:ℝ) (1/2)) (hcontinuous.intervalIntegrable (1/2) 1)
  have hh := add_le_add hfirst hsecond
  rw [hsplit] at hh
  change S*u*(∫ t in (0:ℝ)..1, f t) ≤ 29/50
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hS0 hu0.le)).trans ?_
  rw [mul_add,hscale₁]
  exact (add_le_add_right hscale₂ _).trans angular_tail_constants

noncomputable def angularKernelIntegral (u : ℝ) : ℝ :=
  sqrt (2/π)*u*(∫ v in (0:ℝ)..1, exp (-(u^2*angularPoissonH v)))

/-- The original angular kernel is uniformly bounded by 29/50. -/
theorem angularKernelIntegral_le {u : ℝ} (hu : 0 ≤ u) : angularKernelIntegral u ≤ 29/50 := by
  have hH : Continuous angularPoissonH := by
    have he : angularPoissonH = fun v => 1-v^2+2*v*(v*log v) := by
      funext v
      unfold angularPoissonH
      ring
    rw [he]
    have hc : Continuous (fun v : ℝ => v*log v) := continuous_mul_log
    fun_prop
  have hQ : Continuous angularQuartic := by unfold angularQuartic; fun_prop
  have hcongr : (∫ v in (0:ℝ)..1, exp (-(u^2*angularPoissonH v))) ≤
      ∫ v in (0:ℝ)..1, exp (-(u^2*angularQuartic (1-v))) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (show Continuous (fun v : ℝ => exp (-(u^2*angularPoissonH v)))
        by fun_prop).intervalIntegrable _ _
    · exact (show Continuous (fun v : ℝ => exp (-(u^2*angularQuartic (1-v))))
        by fun_prop).intervalIntegrable _ _
    · intro v hv
      apply exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_left (angularPoissonH_quartic hv.1 hv.2) (sq_nonneg _))
  have he := intervalIntegral.integral_comp_sub_left
    (f:=fun v : ℝ => exp (-(u^2*angularQuartic v))) (a:=0) (b:=1) 1
  norm_num at he
  rw [he] at hcongr
  refine (mul_le_mul_of_nonneg_left hcongr (by positivity : 0 ≤ sqrt (2/π)*u)).trans ?_
  by_cases h : u < 5
  · exact ExactPoly.angularQuarticIntegral_compact hu h
  · exact angularQuarticIntegral_tail (le_of_not_gt h)

#print axioms angularQuarticIntegral_tail
#print axioms angularKernelIntegral_le
end AgrawalIV1
