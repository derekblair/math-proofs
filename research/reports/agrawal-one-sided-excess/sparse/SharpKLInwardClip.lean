import SharpKLInwardFarTilt

namespace SharpKL
open Real Set MeasureTheory

private theorem inward_integral_u_exp_neg (t : ℝ) :
    (∫ u in (0:ℝ)..t, u*exp (-u)) = 1-(1+t)*exp (-t) := by
  let f := fun u : ℝ => -(1+u)*exp (-u)
  have hd (x : ℝ) : HasDerivAt f (x*exp (-x)) x := by
    have hE := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
    have hF := ((hasDerivAt_id x).const_add 1).neg.mul hE
    convert hF using 1
    · funext u
      rfl
    · change x*exp (-x)=(-(1:ℝ))*exp (-x)+(-(1+x))*(exp (-x)*(-1))
      ring
  have hC : Continuous (fun u : ℝ => u*exp (-u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hC.intervalIntegrable _ _)]
  simp [f]
  ring

/-- The upper-side logit shift, expressed through reflection of the
already verified decreasing logistic chart. -/
noncomputable def inwardClipProb (p t : ℝ) : ℝ := 1-clipProb (1-p) t

theorem inwardClip_mem {p t : ℝ} (hp : 0<p) (hp' : p<1) (ht : 0≤t) :
    inwardClipProb p t∈Icc p 1 := by
  have h := clipProb_le_mean (p:=1-p) (by linarith) (by linarith) ht
  have h0 := clipProb_pos (p:=1-p) (by linarith) (by linarith) t
  unfold inwardClipProb
  exact ⟨by linarith only [h],by linarith only [h0]⟩

theorem inwardClip_score {p t : ℝ} (hp : 0<p) (hp' : p<1) (ht : 0≤t) :
    unitUpperKL p (inwardClipProb p t)=clipKL (1-p) t := by
  unfold unitUpperKL
  rw [max_eq_right (inwardClip_mem hp hp' ht).1]
  unfold inwardClipProb clipKL
  have h := unitKL_reflect p (1-clipProb (1-p) t)
  rw [show 1-(1-clipProb (1-p) t)=clipProb (1-p) t by ring] at h
  exact h.symm

theorem inward_clip_var_exp_lower {p t : ℝ} (hp : 0<p) (hp' : p≤1/2)
    (ht : 0≤t) : (p/2)*exp (-t)≤clipVar (1-p) t := by
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  have hD : clipDen (1-p) t≤1 := by
    unfold clipDen
    have hh := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr ht)) hb.le
    linarith only [hh]
  have hDp : 0<clipDen (1-p) t := by
    unfold clipDen
    exact add_pos (sub_pos.mpr hb1) (mul_pos hb (exp_pos _))
  have hD2 : (clipDen (1-p) t)^2≤1 := by
    simpa using pow_le_pow_left₀ hDp.le hD 2
  rw [clipVar_eq hb hb1 t,show 1-(1-p)=p by ring]
  calc
    _ ≤ (1-p)*p*exp (-t) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show (1:ℝ)/2≤1-p by linarith only [hp']) hp.le)
        (exp_pos (-t)).le
      nlinarith only [h]
    _ ≤ _ := by
      have h := div_le_div_of_nonneg_left (show 0≤(1-p)*p*exp (-t) by positivity)
        (pow_pos hDp _) hD2
      simpa only [div_one] using h

theorem inward_logit_clip_rate {p : ℝ} (hp : 1/4≤p) (hp' : p≤1/2) :
    (13/400:ℝ)≤unitUpperKL p (inwardClipProb p 1) := by
  have hp0 : 0<p := by linarith only [hp]
  have hp1 : p<1 := by linarith only [hp']
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  have hP : Continuous (clipProb (1-p)) := continuous_iff_continuousAt.mpr
    fun t => (clipProb_hasDerivAt hb hb1 t).continuousAt
  have hV : Continuous (clipVar (1-p)) := hP.mul (continuous_const.sub hP)
  have hL : (∫ u in (0:ℝ)..1, (p/2)*(u*exp (-u))) ≤ ∫ u in (0:ℝ)..1, u*clipVar (1-p) u := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (show Continuous (fun u : ℝ => (p/2)*(u*exp (-u))) by fun_prop).intervalIntegrable _ _
    · exact (continuous_id.mul hV).intervalIntegrable _ _
    intro u hu
    have hh := mul_le_mul_of_nonneg_left (inward_clip_var_exp_lower hp0 hp' hu.1) hu.1
    nlinarith only [hh]
  rw [intervalIntegral.integral_const_mul,inward_integral_u_exp_neg,←clipKL_integral hb hb1] at hL
  rw [inwardClip_score hp0 hp1 (by norm_num)]
  have hE : exp (-1:ℝ)<37/100 := by
    rw [exp_neg,←one_div]
    apply (div_lt_iff₀ (exp_pos _)).2
    linarith only [exp_one_gt_d9]
  have hh := mul_le_mul_of_nonneg_left hE.le (show 0≤p by linarith only [hp])
  nlinarith only [hL,hh,hp]

/-- In the part of the reflected path still above 1/2, the variance
increases as the path approaches 1/2. -/
theorem inward_clip_var_mono_to_half {p s t : ℝ} (hp : 0<p) (hp' : p<1)
    (hst : s≤t) (ht : 1/2≤clipProb (1-p) t) :
    clipVar (1-p) s≤clipVar (1-p) t := by
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  have hST := clipProb_anti hb hb1 hst
  have h := mul_nonneg (sub_nonneg.mpr hST)
    (show 0≤clipProb (1-p) s+clipProb (1-p) t-1 by linarith only [hST,ht])
  unfold clipVar
  nlinarith only [h]

theorem inward_clip_KL_quadratic_to_half {p t : ℝ} (hp : 0<p) (hp' : p<1)
    (ht0 : 0≤t) (ht : 1/2≤clipProb (1-p) t) :
    clipKL (1-p) t≤clipVar (1-p) t*(t^2/2) := by
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  have hP : Continuous (clipProb (1-p)) := continuous_iff_continuousAt.mpr
    fun u => (clipProb_hasDerivAt hb hb1 u).continuousAt
  have hV : Continuous (clipVar (1-p)) := hP.mul (continuous_const.sub hP)
  rw [clipKL_integral hb hb1]
  have h : (∫ u in (0:ℝ)..t, u*clipVar (1-p) u) ≤
      ∫ u in (0:ℝ)..t, clipVar (1-p) t*u := by
    apply intervalIntegral.integral_mono_on ht0
      ((continuous_id.mul hV).intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    intro u hu
    have hh := mul_le_mul_of_nonneg_left (inward_clip_var_mono_to_half hp hp' hu.2 ht) hu.1
    change u*clipVar (1-p) u ≤ clipVar (1-p) t*u
    simpa only [mul_comm u] using hh
  refine h.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,integral_id]
  ring

noncomputable def inwardHalfTime (p : ℝ) : ℝ := log ((1-p)/p)

theorem inwardHalfTime_nonneg {p : ℝ} (hp : 0<p) (hp' : p≤1/2) :
    0 ≤ inwardHalfTime p := by
  unfold inwardHalfTime
  exact log_nonneg ((le_div_iff₀ hp).2 (by linarith only [hp']))

theorem clipProb_at_inwardHalfTime {p : ℝ} (hp : 0<p) (hp' : p<1) :
    clipProb (1-p) (inwardHalfTime p)=1/2 := by
  have hq := sub_pos.mpr hp'
  have hE : exp (-inwardHalfTime p)=p/(1-p) := by
    rw [inwardHalfTime,exp_neg,exp_log (div_pos hq hp),inv_div]
  unfold clipProb clipDen
  rw [hE,show 1-(1-p)=p by ring,
    show (1-p)*(p/(1-p))=p by field_simp [hq.ne']]
  field_simp [hp.ne'] <;> norm_num

theorem inward_clip_var_lower_to_half {p t : ℝ} (hp : 0<p) (hp' : p≤1/2)
    (ht : 0≤t) (ht' : t ≤ inwardHalfTime p) :
    p/2≤clipVar (1-p) t := by
  have hp1 : p<1 := by linarith only [hp']
  have hh := clipProb_anti (p:=1-p) (by linarith only [hp']) (by linarith only [hp]) ht'
  rw [clipProb_at_inwardHalfTime hp hp1] at hh
  have hV := inward_clip_var_mono_to_half hp hp1 ht hh
  have he : clipVar (1-p) 0 = (1-p)*p := by unfold clipVar; rw [clipProb_zero]; ring
  rw [he] at hV
  have hM := mul_le_mul_of_nonneg_right (show (1:ℝ)/2≤1-p by linarith only [hp']) hp.le
  nlinarith only [hV,hM]

#print axioms inward_clip_var_lower_to_half
#print axioms inwardClip_score
#print axioms inward_logit_clip_rate
#print axioms inward_clip_KL_quadratic_to_half
end SharpKL
