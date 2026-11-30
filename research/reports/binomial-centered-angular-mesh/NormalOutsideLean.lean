namespace AgrawalIV1

open Real Set

private theorem normalKL_continuous {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Continuous (fun u => normalKL u p) := by
  have h : (fun u => normalKL u p) =
      fun u => p*((u/p)*log (u/p)) + (1-p)*(((1-u)/(1-p))*log ((1-u)/(1-p))) := by
    funext u
    unfold normalKL
    have hp' : p ≠ 0 := hp.ne'
    have hq' : 1-p ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp
  rw [h]
  exact ((continuous_mul_log.comp (continuous_id.div_const p)).const_mul p).add
    ((continuous_mul_log.comp ((continuous_const.sub continuous_id).div_const (1-p))).const_mul (1-p))

private theorem normalKL_on_left {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    AntitoneOn (fun u => normalKL u p) (Icc 0 p) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 p) (normalKL_continuous hp hp1).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    exact (normalKL_hasDerivAt hu.1 (hu.2.trans hp1) hp hp1).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(normalKL_hasDerivAt hu.1 (hu.2.trans hp1) hp hp1).deriv]
    unfold normalSlope
    have h1 : u/p ≤ 1 := (div_le_one hp).2 hu.2.le
    have h2 : 1 ≤ (1-u)/(1-p) := (le_div_iff₀ (sub_pos.mpr hp1)).2 (by linarith [hu.2])
    exact sub_nonpos.mpr ((log_nonpos (div_nonneg hu.1.le hp.le) h1).trans (log_nonneg h2))

private theorem normalKL_on_right {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    MonotoneOn (fun u => normalKL u p) (Icc p 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc p 1) (normalKL_continuous hp hp1).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    exact (normalKL_hasDerivAt (hp.trans hu.1) hu.2 hp hp1).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(normalKL_hasDerivAt (hp.trans hu.1) hu.2 hp hp1).deriv]
    unfold normalSlope
    have h1 : 1 ≤ u/p := (le_div_iff₀ hp).2 (by simpa using hu.1.le)
    have h2 : (1-u)/(1-p) ≤ 1 := (div_le_one (sub_pos.mpr hp1)).2 (by linarith [hu.1])
    exact sub_nonneg.mpr ((log_nonpos (div_nonneg (sub_pos.mpr hu.2).le
      (sub_pos.mpr hp1).le) h2).trans (log_nonneg h1))

/-- Beyond the normal window, including the zero and one endpoints,
the Bernoulli KL deviance is large enough for the Chernoff tail argument. -/
theorem normalKL_outside_window {u p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (haway : p*(1-p)/3 ≤ |u-p|) :
    p*(1-p)/24 ≤ normalKL u p := by
  have hp1 : p < 1 := by linarith
  have hv : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  rcases le_total u p with hul | hur
  · have hu0 : u-p ≤ 0 := sub_nonpos.mpr hul
    rw [abs_of_nonpos hu0] at haway
    have ha : u ≤ p-p*(1-p)*(1/3) := by linarith
    have h := normalKL_window_left hp hp' (show 0 ≤ (1/3:ℝ) by norm_num) le_rfl
    have hm := normalKL_on_left hp hp1
      (show u ∈ Icc 0 p from ⟨hu,hul⟩)
      (show p-p*(1-p)*(1/3) ∈ Icc 0 p from
        ⟨hu.trans ha, sub_le_self _ (by positivity)⟩) ha
    apply le_trans _ (h.trans hm)
    calc
      p*(1-p)/24 ≤ p*(1-p)/18 := by linarith
      _ = (p*(1-p)*(1/3))^2/(2*p*(1-p)) := by
        field_simp [hp.ne', (sub_pos.mpr hp1).ne']
        <;> ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hur)] at haway
    have ha : p+p*(1-p)*(1/3) ≤ u := by linarith
    have h := normalKL_window_right hp hp' (show 0 ≤ (1/3:ℝ) by norm_num) le_rfl
    have hm := normalKL_on_right hp hp1
      (show p+p*(1-p)*(1/3) ∈ Icc p 1 from
        ⟨le_add_of_nonneg_right (by positivity), ha.trans hu'⟩)
      (show u ∈ Icc p 1 from ⟨hur,hu'⟩) ha
    apply le_trans _ (h.trans hm)
    apply le_of_eq
    field_simp [hp.ne', (sub_pos.mpr hp1).ne']
    <;> ring

#print axioms normalKL_outside_window
end AgrawalIV1
