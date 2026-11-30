namespace BinomialAngularKL
open Real Set MeasureTheory AgrawalIV1

private theorem centered_angular_h_continuous : Continuous angularPoissonH := by
  unfold angularPoissonH
  have hc : Continuous (fun v : ℝ => v*log v) := continuous_mul_log
  have h := ((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).sub (continuous_id.pow 2)).add
    ((continuous_const.mul continuous_id).mul hc : Continuous (fun v : ℝ => (2*v)*(v*log v)))
  convert h using 1
  ext v
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,id_eq]
  ring

private theorem centered_angle_pos {p : ℝ} (hp : 0<p) : 0 < angle p :=
  arcsin_pos.2 (sqrt_pos.2 hp)

private theorem centered_poisson_rescale {b v : ℝ} (hb : 0<b) (hv : 0<v) :
    poissonAngle (v*b) b = b^2*angularPoissonH v := by
  unfold poissonAngle angularPoissonH
  have he : (v*b)^2/b^2=v^2 := by field_simp [hb.ne']
  rw [he,log_pow]
  push_cast
  ring

namespace CenteredPoisson

/-- The left half of the angular KL integral is bounded by the unreflected
Poisson angular kernel. -/
theorem left {T p : ℝ} (hT : 0<T) (hp : 0<p) (hp1 : p<1) :
    sqrt (2/π)*T*(∫ t in (0:ℝ)..angle p, exp (-(T^2)*bernKL (angleProb t) p)) ≤
      angularKernelIntegral (T*angle p) := by
  let b := angle p
  let f := fun t : ℝ => exp (-(T^2)*bernKL (angleProb t) p)
  let h := fun t : ℝ => exp (-((T*b)^2*angularPoissonH t))
  have hb : 0<b := centered_angle_pos hp
  have hb1 : b<π/2 := by
    apply arcsin_lt_pi_div_two.2
    simpa using sqrt_lt_sqrt hp.le hp1
  have hf : Continuous f :=
    continuous_exp.comp (continuous_const.mul
      ((bernKL_continuous p hp.ne' (sub_pos.mpr hp1).ne').comp (by unfold angleProb; fun_prop)))
  have hh : Continuous h :=
    continuous_exp.comp ((continuous_const.mul centered_angular_h_continuous).neg)
  have hpoint (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : f (v*b) ≤ h v := by
    have hvb : 0<v*b := mul_pos hv.1 hb
    have hvb' : v*b≤b := by nlinarith [mul_nonneg (sub_nonneg.mpr hv.2.le) hb.le]
    have H := bernKL_sin_ge_poissonAngle hvb hvb' hb1
    rw [centered_poisson_rescale hb hv.1] at H
    dsimp only [f,h,angleProb]
    have hpb : sin b ^ 2 = p := angleProb_angle hp.le hp1.le
    rw [hpb] at H
    apply exp_le_exp.mpr
    have M := mul_le_mul_of_nonneg_left H (sq_nonneg T)
    nlinarith only [M]
  have HI := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) zero_le_one
    ((hf.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
    (hh.intervalIntegrable 0 1) hpoint
  have he : (∫ v in (0:ℝ)..1, f (v*b)) = b⁻¹*(∫ t in (0:ℝ)..b, f t) := by
    rw [intervalIntegral.integral_comp_mul_right f hb.ne',zero_mul,one_mul,smul_eq_mul]
  change (∫ v in (0:ℝ)..1, f (v*b)) ≤ (∫ v in (0:ℝ)..1, h v) at HI
  rw [he] at HI
  have HS := (inv_mul_le_iff₀ hb).1 HI
  have HH := mul_le_mul_of_nonneg_left HS (show 0 ≤ sqrt (2/π)*T by positivity)
  change sqrt (2/π)*T*(∫ t in (0:ℝ)..b, f t) ≤ angularKernelIntegral (T*b)
  rw [angularKernelIntegral]
  exact HH.trans_eq (by dsimp [h]; ring)

private theorem angleProb_pi_half_sub (t : ℝ) : angleProb (π/2-t)=1-angleProb t := by
  unfold angleProb
  rw [sin_pi_div_two_sub]
  linarith [sin_sq_add_cos_sq t]

/-- The original integral is controlled by the sum of the two Poisson
angular kernels, with the same endpoint parameters as the binomial sum. -/
theorem coefficient {T p : ℝ} (hT : 0<T) (hp : 0<p) (hp1 : p<1) :
    sharpCoefficient (T^2) p ≤
      angularKernelIntegral (T*angle p)+angularKernelIntegral (T*(π/2-angle p)) := by
  let b := angle p
  let c := π/2-b
  let f := fun t : ℝ => exp (-(T^2)*bernKL (angleProb t) p)
  let g := fun t : ℝ => exp (-(T^2)*bernKL (angleProb t) (1-p))
  have hb : 0≤b := (centered_angle_pos hp).le
  have hb1 : b≤π/2 := mode_mem.2
  have hf : Continuous f :=
    continuous_exp.comp (continuous_const.mul
      ((bernKL_continuous p hp.ne' (sub_pos.mpr hp1).ne').comp (by unfold angleProb; fun_prop)))
  have hfg (t : ℝ) : f t=g (π/2-t) := by
    dsimp [f,g]
    rw [angleProb_pi_half_sub,bernKL_reflect]
  have hr : (∫ t in b..(π/2), f t) = ∫ t in (0:ℝ)..c, g t := by
    simp only [hfg]
    rw [intervalIntegral.integral_comp_sub_left g (π/2),sub_self]
  have hi : (∫ t, sharpAngularKernel (T^2) p t) =
      (∫ t in (0:ℝ)..b, f t)+(∫ t in (0:ℝ)..c, g t) := by
    unfold sharpAngularKernel
    change (∫ t, (Icc (0:ℝ) (π/2)).indicator f t) = _
    rw [MeasureTheory.integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (show 0≤π/2 by positivity),
      ←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ:=volume) 0 b)
        (hf.intervalIntegrable (μ:=volume) b (π/2)),hr]
  have hs : sqrt (2*T^2/π)=sqrt (2/π)*T := by
    rw [show 2*T^2/π=(2/π)*T^2 by ring,sqrt_mul (by positivity : (0:ℝ)≤2/π),sqrt_sq hT.le]
  rw [sharpCoefficient,hi,hs,mul_add]
  apply add_le_add
  · exact left hT hp hp1
  · have H := left hT (show 0<1-p by linarith) (show 1-p<1 by linarith)
    rw [angle_reflection hp.le hp1.le] at H
    exact H

#print axioms coefficient
end CenteredPoisson
end BinomialAngularKL

namespace BinomialAngularKL
open Real AgrawalIV1

/-- Analytic reduction of the original finite moment, with no numerical guard. -/
theorem centered_poisson_reduction {n : ℕ} (hn : 2≤n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    let a := 1-x
    let T := sqrt (a*n)
    sqrt a * tiltedSum n p x ≤ angularKernelIntegral (T*angle p) +
      angularKernelIntegral (T*(π/2-angle p)) +
      sqrt a * (angularMeshError (n:ℝ) + p^(T^2)+(1-p)^(T^2)) := by
  dsimp only
  let a := 1-x
  let T := sqrt (a*n)
  have ha : 0<a := sub_pos.mpr hx
  have hs : 0<sqrt a := sqrt_pos.2 ha
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hT : 0<T := sqrt_pos.2 (mul_pos ha hn0)
  have he : T^2=a*n := sq_sqrt (mul_pos ha hn0).le
  have H := centered_sharp_comparison hn hp hp1 hx
  change tiltedSum n p x ≤ p^(a*(n:ℝ))+(1-p)^(a*(n:ℝ))+
      angularMeshError (n:ℝ)+sharpCoefficient (a*(n:ℝ)) p/sqrt a at H
  rw [←he] at H
  change sqrt a * tiltedSum n p x ≤ angularKernelIntegral (T*angle p)+
    angularKernelIntegral (T*(π/2-angle p))+sqrt a*(angularMeshError (n:ℝ)+p^(T^2)+(1-p)^(T^2))
  apply (mul_le_mul_of_nonneg_left H hs.le).trans
  rw [mul_add,show sqrt a*(sharpCoefficient (T^2) p/sqrt a)=sharpCoefficient (T^2) p by
    field_simp [hs.ne']]
  linarith only [CenteredPoisson.coefficient hT hp hp1,
    show sqrt a*(p^(T^2)+(1-p)^(T^2)+angularMeshError (n:ℝ))=
      sqrt a*(angularMeshError (n:ℝ)+p^(T^2)+(1-p)^(T^2)) by ring]

#print axioms centered_poisson_reduction
end BinomialAngularKL
