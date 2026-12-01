import SharpKLInwardClip
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace SharpKL
open Real Set MeasureTheory

private noncomputable def rootExp (z : ℝ) : ℝ := sqrt z*exp (-z)

private theorem rootExp_cont : Continuous rootExp := by unfold rootExp; fun_prop

private theorem rootExp_nonneg (z : ℝ) : 0≤rootExp z := by unfold rootExp; positivity

private theorem rootExp_Ioi : (∫ z in Ioi (0:ℝ), rootExp z) = sqrt π/2 := by
  have h := Real.Gamma_eq_integral (s:=3/2) (by norm_num)
  have hγ : Gamma (3/2:ℝ)=(1/2:ℝ)*sqrt π := by
    rw [show (3/2:ℝ)=1/2+1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hγ,show (3/2:ℝ)-1=1/2 by norm_num] at h
  simp_rw [←Real.sqrt_eq_rpow] at h
  simpa [rootExp,mul_comm,div_eq_mul_inv] using h.symm

private theorem rootExp_integrable : IntegrableOn rootExp (Ioi (0:ℝ)) := by
  have h := Real.GammaIntegral_convergent (s:=3/2) (by norm_num)
  rw [show (3/2:ℝ)-1=1/2 by norm_num] at h
  simp_rw [←Real.sqrt_eq_rpow] at h
  change IntegrableOn (fun z : ℝ => sqrt z*exp (-z)) (Ioi (0:ℝ))
  simpa only [mul_comm] using h

private theorem rootExp_prefix {z : ℝ} (hz : 0≤z) :
    (∫ t in (0:ℝ)..z, rootExp t)≤sqrt π/2 := by
  rw [intervalIntegral.integral_of_le hz,←rootExp_Ioi]
  exact setIntegral_mono_set rootExp_integrable (Filter.Eventually.of_forall rootExp_nonneg)
    (Filter.Eventually.of_forall fun _ h => h.1)

private theorem clipVar_continuous {p : ℝ} (hp : 0<p) (hp' : p<1) : Continuous (clipVar p) := by
  have h : Continuous (clipProb p) := continuous_iff_continuousAt.mpr
    fun t => (clipProb_hasDerivAt hp hp' t).continuousAt
  exact h.mul (continuous_const.sub h)

private theorem clipKL_continuous {p : ℝ} (hp : 0<p) (hp' : p<1) : Continuous (clipKL p) :=
    continuous_iff_continuousAt.mpr fun t => (clipKL_hasDerivAt hp hp' t).continuousAt

private theorem clipKL_nonneg {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) : 0≤clipKL p t :=
    unitKL_nonneg hp hp' ⟨(clipProb_pos hp hp' t).le,(clipProb_lt_one hp hp' t).le⟩

private theorem inward_density_comparison {p σ t : ℝ} (hp : 0<p) (hp' : p≤1/2) (hσ : 0≤σ)
    (ht : t∈Icc (0:ℝ) (inwardHalfTime p)) :
    sqrt (2*σ/π)*sqrt (clipVar (1-p) t)*kernel (σ*clipKL (1-p) t) ≤
      sqrt (2*(1/2)/π)*rootExp (σ*clipKL (1-p) t)*(σ*t*clipVar (1-p) t) := by
  let v := clipVar (1-p) t
  let C : ℝ := 1/2
  let z := σ*clipKL (1-p) t
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  have hp1 : p<1 := by linarith only [hp']
  have hv : 0≤v := (clipVar_pos hb hb1 t).le
  have hC : 0≤C := by norm_num [C]
  have hz : 0≤z := mul_nonneg hσ (clipKL_nonneg hb hb1 t)
  have ht0 := ht.1
  have htH := clipProb_anti hb hb1 ht.2
  rw [clipProb_at_inwardHalfTime hp hp1] at htH
  have hD₀ := inward_clip_KL_quadratic_to_half hp hp1 ht.1 htH
  have hD : z≤σ*(v*(C*t^2)) := by
    simpa only [z,v,C,div_eq_mul_inv,one_mul, mul_comm ((2:ℝ)⁻¹)] using mul_le_mul_of_nonneg_left hD₀ hσ
  have hA : sqrt (2*σ/π)*sqrt v*sqrt z≤sqrt (2*C/π)*(σ*t*v) := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    simp only [←pow_two,mul_pow,sq_sqrt (by positivity : 0≤2*σ/π),
      sq_sqrt hv,sq_sqrt hz,sq_sqrt (by positivity : 0≤2*C/π)]
    calc
      _ ≤ (2*σ/π)*v*(σ*(v*(C*t^2))) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = _ := by ring
  change sqrt (2*σ/π)*sqrt v*kernel z≤sqrt (2*C/π)*rootExp z*(σ*t*v)
  have hn := mul_le_mul_of_nonneg_right hA (rootExp_nonneg z)
  unfold kernel rootExp at *
  calc
    _ = (sqrt (2*σ/π)*sqrt v*sqrt z)*(sqrt z*exp (-z)) := by
      have hss := sq_sqrt hz
      linear_combination -(sqrt (2*σ/π)*sqrt v*exp (-z))*hss
    _ ≤ (sqrt (2*C/π)*(σ*t*v))*(sqrt z*exp (-z)) := hn
    _ = _ := by ring

theorem inward_logit_integral_to_half {p σ : ℝ} (hp : 0<p) (hp' : p≤1/2) (hσ : 0≤σ) :
    (∫ t in (0:ℝ)..inwardHalfTime p, sqrt (2*σ/π)*sqrt (clipVar (1-p) t)*kernel (σ*clipKL (1-p) t))≤1/2 := by
  let C : ℝ := 1/2
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  let f := fun t : ℝ => σ*clipKL (1-p) t
  let f' := fun t : ℝ => σ*t*clipVar (1-p) t
  have hf (t : ℝ) : HasDerivAt f (f' t) t := by
    have hd := (clipKL_hasDerivAt hb hb1 t).const_mul σ
    convert hd using 1
    dsimp [f']
    ring
  have hfc : Continuous f := continuous_const.mul (clipKL_continuous hb hb1)
  have hpC : Continuous f' := (continuous_const.mul continuous_id).mul (clipVar_continuous hb hb1)
  have hcv : (∫ t in (0:ℝ)..inwardHalfTime p, rootExp (f t)*f' t) = ∫ t in (0:ℝ)..f (inwardHalfTime p), rootExp t := by
    have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=inwardHalfTime p)
      (fun t _ => hf t) hpC.continuousOn rootExp_cont
    have h0 : f 0=0 := by simp [f,clipKL_zero]
    simpa only [h0,Function.comp_apply] using h
  have hK : Continuous kernel := by unfold kernel; fun_prop
  have hL : Continuous (fun t : ℝ => sqrt (2*σ/π)*sqrt (clipVar (1-p) t)*kernel (f t)) :=
    (continuous_const.mul (continuous_sqrt.comp (clipVar_continuous hb hb1))).mul (hK.comp hfc)
  have hR : Continuous (fun t : ℝ => sqrt (2*C/π)*(rootExp (f t)*f' t)) :=
    continuous_const.mul ((rootExp_cont.comp hfc).mul hpC)
  have h := intervalIntegral.integral_mono_on (μ:=volume) (inwardHalfTime_nonneg hp hp')
    (hL.intervalIntegrable _ _) (hR.intervalIntegrable _ _) (fun t ht => by
      have hi := inward_density_comparison hp hp' hσ ht
      simpa only [f,f',C,mul_assoc] using hi)
  change (∫ t in (0:ℝ)..inwardHalfTime p, sqrt (2*σ/π)*sqrt (clipVar (1-p) t)*kernel (f t)) ≤
    ∫ t in (0:ℝ)..inwardHalfTime p, sqrt (2*C/π)*(rootExp (f t)*f' t) at h
  rw [intervalIntegral.integral_const_mul,hcv] at h
  apply h.trans
  have hz : 0≤f (inwardHalfTime p) := mul_nonneg hσ (clipKL_nonneg hb hb1 (inwardHalfTime p))
  apply (mul_le_mul_of_nonneg_left (rootExp_prefix hz) (sqrt_nonneg _)).trans
  have hC : 0≤C := by norm_num [C]
  have he : sqrt (2*C/π)*(sqrt π/2)=sqrt (2*C)/2 := by
    rw [Real.sqrt_div (by positivity : 0≤2*C)]
    have hπ : 0<sqrt π := sqrt_pos.mpr pi_pos
    field_simp [hπ.ne']
  rw [he]
  norm_num [C]

#print axioms inward_logit_integral_to_half
end SharpKL
