import SharpKLOutwardLogit

namespace SharpKL
open Real Set MeasureTheory

private theorem integral_u_exp_neg (t : ℝ) :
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

private theorem exp_quad_remainder_integral (t : ℝ) :
    exp t-1-t = t^2*(∫ u in (0:ℝ)..1, (1-u)*exp (t*u)) := by
  let f := fun u : ℝ => (t+1-t*u)*exp (t*u)
  have hd (x : ℝ) : HasDerivAt f (t^2*((1-x)*exp (t*x))) x := by
    have hX := (hasDerivAt_id x).const_mul t
    have hA := (hasDerivAt_const x (t+1)).sub hX
    have hE := (Real.hasDerivAt_exp (t*x)).comp x hX
    have hF := hA.mul hE
    convert hF using 1
    · rfl
    · change t^2*((1-x)*exp (t*x)) = (0-t*1)*exp (t*x)+(t+1-t*x)*(exp (t*x)*(t*1))
      ring
  have hC : Continuous (fun u : ℝ => t^2*((1-u)*exp (t*u))) := by fun_prop
  rw [←intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hC.intervalIntegrable _ _)]
  simp [f]
  ring

theorem exp_quadratic_remainder_on_unit {t : ℝ} (h : t≤1) :
    exp t-1-t ≤ (exp 1-2)*t^2 := by
  have he : (∫ u in (0:ℝ)..1, (1-u)*exp (t*u)) ≤ ∫ u in (0:ℝ)..1, (1-u)*exp u := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (show Continuous (fun u : ℝ => (1-u)*exp (t*u)) by fun_prop).intervalIntegrable _ _
    · exact (show Continuous (fun u : ℝ => (1-u)*exp u) by fun_prop).intervalIntegrable _ _
    intro u hu
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (sub_nonneg.mpr hu.2)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h hu.1
  rw [exp_quad_remainder_integral t]
  have h1 := exp_quad_remainder_integral 1
  norm_num at h1
  rw [←show (∫ u in (0:ℝ)..1, (1-u)*exp u)=exp 1-2 by linarith only [h1]]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left he (sq_nonneg t)

private theorem clipVar_cont {p : ℝ} (hp : 0<p) (hp' : p<1) : Continuous (clipVar p) := by
  have h : Continuous (clipProb p) := continuous_iff_continuousAt.mpr
    fun t => (clipProb_hasDerivAt hp hp' t).continuousAt
  exact h.mul (continuous_const.sub h)

theorem clipKL_one_lower {p : ℝ} (hp : 0<p) (hp' : p≤1/2) :
    (13/100:ℝ)*p < clipKL p 1 := by
  have hp1 : p<1 := by linarith only [hp']
  have h : (∫ u in (0:ℝ)..1, (p/2)*(u*exp (-u))) ≤ ∫ u in (0:ℝ)..1, u*clipVar p u := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (show Continuous (fun u : ℝ => (p/2)*(u*exp (-u))) by fun_prop).intervalIntegrable _ _
    · exact (continuous_id.mul (clipVar_cont hp hp1)).intervalIntegrable _ _
    intro u hu
    have hh := mul_le_mul_of_nonneg_left (clipVar_exp_lower hp hp' hu.1) hu.1
    nlinarith only [hh]
  rw [intervalIntegral.integral_const_mul,integral_u_exp_neg,←clipKL_integral hp hp1] at h
  have hE : exp (-1:ℝ)<37/100 := by
    rw [exp_neg,←one_div]
    apply (div_lt_iff₀ (exp_pos _)).2
    linarith only [exp_one_gt_d9]
  have hA : (13/100:ℝ)<(1/2)*(1-(1+1)*exp (-1)) := by linarith only [hE]
  have hC := mul_lt_mul_of_pos_right hA hp
  apply lt_of_lt_of_le _ h
  nlinarith only [hC]

theorem clipKL_le_variance_remainder {p t : ℝ} (hp : 0<p) (hp' : p<1)
    (ht : 0≤t) : clipKL p t≤clipVar p t*(exp t-1-t) := by
  have h : (∫ u in (0:ℝ)..t, u*clipVar p u) ≤
      ∫ u in (0:ℝ)..t, (exp t*clipVar p t)*(u*exp (-u)) := by
    apply intervalIntegral.integral_mono_on ht
    · exact (continuous_id.mul (clipVar_cont hp hp')).intervalIntegrable _ _
    · exact (show Continuous (fun u : ℝ => (exp t*clipVar p t)*(u*exp (-u))) by fun_prop).intervalIntegrable _ _
    intro u hu
    have ht' := clipVar_exp_compare hp hp' hu.2
    rw [sub_eq_add_neg,exp_add] at ht'
    have hh := mul_le_mul_of_nonneg_left ht' hu.1
    nlinarith only [hh]
  rw [←clipKL_integral hp hp',intervalIntegral.integral_const_mul,integral_u_exp_neg] at h
  apply h.trans_eq
  have he : exp t*exp (-t)=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  calc
    _ = clipVar p t*(exp t-(1+t)*(exp t*exp (-t))) := by ring
    _ = _ := by rw [he]; ring

theorem clipKL_variance_quadratic {p t : ℝ} (hp : 0<p) (hp' : p<1)
    (ht : 0≤t) (ht' : t≤1) :
    clipKL p t≤clipVar p t*((exp 1-2)*t^2) :=
  (clipKL_le_variance_remainder hp hp' ht).trans
    (mul_le_mul_of_nonneg_left (exp_quadratic_remainder_on_unit ht') (clipVar_pos hp hp' t).le)

#print axioms clipKL_one_lower
#print axioms clipKL_variance_quadratic
end SharpKL
