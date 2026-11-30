namespace AgrawalIV1

open Real Set

private noncomputable def angularCorrection : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, t => angularCorrection j t+2*t^(j+4)/(((j:ℝ)+4)*((j:ℝ)+3))

/-- Degree at most j+4, where j=0 is the quartic minorant. -/
noncomputable def angularPoly (j : ℕ) (t : ℝ) : ℝ :=
  angularQuartic t+(1-t)*angularCorrection j t

private noncomputable def angularError (j : ℕ) (v : ℝ) : ℝ :=
  angularD v-angularCorrection j (1-v)

private noncomputable def angularErrorSlope : ℕ → ℝ → ℝ
  | 0, v => angularA v
  | j+1, v => angularErrorSlope j v+2*(1-v)^(j+3)/((j:ℝ)+3)

private theorem angularError_hasDerivAt (j : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (angularError j) (angularErrorSlope j v) v := by
  induction j with
  | zero =>
    have he : angularError 0 = angularD := by funext x; simp [angularError,angularCorrection]
    rw [he]
    exact angularD_deriv hv
  | succ j ih =>
    have hel : angularError (j+1) =
        fun x => angularError j x-2*(1-x)^(j+4)/(((j:ℝ)+4)*((j:ℝ)+3)) := by
      funext x
      simp only [angularError,angularCorrection]
      ring
    have h1 : HasDerivAt (fun x : ℝ => 1-x) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub 1
    rw [hel]
    convert ih.sub ((((h1.pow (j+4)).const_mul 2)).div_const (((j:ℝ)+4)*((j:ℝ)+3))) using 1
    simp only [angularErrorSlope,show j+4-1=j+3 by omega,Nat.cast_add, Nat.cast_ofNat]
    have hd₁ : (j:ℝ)+4 ≠ 0 := by positivity
    have hd₂ : (j:ℝ)+3 ≠ 0 := by positivity
    field_simp [hd₁,hd₂]
    <;> ring

private theorem angularErrorSlope_hasDerivAt (j : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (angularErrorSlope j) (2*(1-v)^(j+2)/v) v := by
  induction j with
  | zero =>
    have H := angularA_deriv hv
    simp only [angularErrorSlope,zero_add]
    convert H using 1
    ring
  | succ j ih =>
    have h1 : HasDerivAt (fun x : ℝ => 1-x) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub 1
    have h := ih.add ((((h1.pow (j+3)).const_mul 2)).div_const ((j:ℝ)+3))
    convert h using 1
    · rfl
    · simp only [show j+3-1=j+2 by omega,show j+1+2=(j+2)+1 by omega,
          Nat.cast_add,Nat.cast_ofNat,pow_succ]
      have hd : (j:ℝ)+3 ≠ 0 := by positivity
      field_simp [hd,hv.ne']
      <;> ring

private theorem angularCorrection_one (j : ℕ) : angularCorrection j 0=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [angularCorrection,ih,zero_pow (show j+4≠0 by omega)]

private theorem angularError_one (j : ℕ) : angularError j 1=0 := by
  norm_num [angularError,angularCorrection_one,angularD]

private theorem angularErrorSlope_one (j : ℕ) : angularErrorSlope j 1=0 := by
  induction j with
  | zero => norm_num [angularErrorSlope,angularA]
  | succ j ih =>
    simp [angularErrorSlope,ih,zero_pow (show j+3≠0 by omega)]

theorem angularPoly_minorant (j : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    angularPoly j (1-v) ≤ angularPoissonH v := by
  rcases eq_or_lt_of_le hv with hz | hp
  · rw [← hz]
    norm_num [angularPoly,angularQuartic,angularPoissonH]
  have hm := interval_mono_of_derivative_nonneg (a:=v) (b:=1)
    (fun x hx => angularErrorSlope_hasDerivAt j (hp.trans_le hx.1)) (by
      intro x hx
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr hx.2) _))
        (hp.trans_le hx.1).le)
  have ha (x : ℝ) (hx : x ∈ Icc v 1) : angularErrorSlope j x ≤ 0 := by
    have h := hm hx ⟨hv',le_rfl⟩ hx.2
    rwa [angularErrorSlope_one] at h
  have hanti := interval_anti_of_derivative_nonpos (a:=v) (b:=1)
    (fun x hx => angularError_hasDerivAt j (hp.trans_le hx.1)) ha
  have h0 := hanti ⟨le_rfl,hv'⟩ ⟨hv',le_rfl⟩ hv'
  rw [angularError_one] at h0
  have he : angularPoissonH v-angularPoly j (1-v) = v*angularError j v := by
    unfold angularPoissonH angularPoly angularQuartic angularError angularD
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg hv h0)

private theorem angularCorrection_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ angularCorrection j t := by
  induction j with
  | zero => simp [angularCorrection]
  | succ j ih =>
    exact add_nonneg ih (by positivity)

theorem angularQuartic_le_angularPoly (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    angularQuartic t ≤ angularPoly j t := by
  unfold angularPoly
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht') (angularCorrection_nonneg j ht))

/-- The exact degree-12 expression used by the adaptive joint replay. -/
theorem angularPoly_twelve_expr (t : ℝ) :
    angularPoly 8 t =
      2*t^2-(2/3)*t^3-(1/6)*t^4-(1/15)*t^5-(1/30)*t^6-
      (2/105)*t^7-(1/84)*t^8-(1/126)*t^9-(1/180)*t^10-
      (2/495)*t^11-(1/55)*t^12 := by
  norm_num [angularPoly,angularQuartic,angularCorrection]
  ring

#print axioms angularPoly_minorant
#print axioms angularPoly_twelve_expr
end AgrawalIV1
