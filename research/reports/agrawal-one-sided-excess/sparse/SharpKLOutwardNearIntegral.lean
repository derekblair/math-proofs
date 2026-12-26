import SharpKLOutwardClipIntegral
import SharpKLOutwardFarCounts

namespace SharpKL
open Real Set MeasureTheory

noncomputable def nearClamp (p r : ℝ) : ℝ := min p (max (clipProb p 1) r)

noncomputable def nearWeight (p r : ℝ) : ℝ :=
    (sqrt (nearClamp p r*(1-nearClamp p r)))⁻¹

noncomputable def nearKernel (p σ r : ℝ) : ℝ := kernel (σ*unitKL p (nearClamp p r))

noncomputable def nearDensity (p σ r : ℝ) : ℝ := nearKernel p σ r*nearWeight p r

theorem nearClamp_mem {p : ℝ} (hp : 0<p) (hp' : p<1) (r : ℝ) :
    nearClamp p r ∈ Icc (clipProb p 1) p := by
  have h := clipProb_le_mean hp hp' (t:=1) (by norm_num)
  unfold nearClamp
  exact ⟨le_min h (le_max_left _ _),min_le_left _ _⟩

theorem nearClamp_eq {p r : ℝ} (hr : r∈Icc (clipProb p 1) p) :
    nearClamp p r=r := by
  unfold nearClamp
  rw [max_eq_right hr.1,min_eq_right hr.2]

theorem nearClamp_continuous (p : ℝ) : Continuous (nearClamp p) := by
  unfold nearClamp
  exact continuous_const.min (continuous_const.max continuous_id)

theorem nearWeight_continuous {p : ℝ} (hp : 0<p) (hp' : p<1) : Continuous (nearWeight p) := by
  have hC := nearClamp_continuous p
  have hV : Continuous (fun r => sqrt (nearClamp p r*(1-nearClamp p r))) :=
    continuous_sqrt.comp (hC.mul (continuous_const.sub hC))
  apply hV.inv₀
  intro r
  have hr := nearClamp_mem hp hp' r
  exact (sqrt_pos.mpr (mul_pos ((clipProb_pos hp hp' 1).trans_le hr.1)
    (sub_pos.mpr (hr.2.trans_lt hp')))).ne'

theorem nearKernel_continuous (p σ : ℝ) : Continuous (nearKernel p σ) := by
  have hK : Continuous kernel := by unfold kernel; fun_prop
  exact hK.comp (continuous_const.mul ((unitKL_continuous p).comp (nearClamp_continuous p)))

theorem nearDensity_continuous {p : ℝ} (hp : 0<p) (hp' : p<1) (σ : ℝ) :
    Continuous (nearDensity p σ) := (nearKernel_continuous p σ).mul (nearWeight_continuous hp hp')

theorem nearKernel_nonneg {p σ : ℝ} (hp : 0<p) (hp' : p<1) (hσ : 0≤σ) (r : ℝ) :
    0≤nearKernel p σ r := by
  have h := nearClamp_mem hp hp' r
  have hZ : 0≤σ*unitKL p (nearClamp p r) :=
    mul_nonneg hσ (unitKL_nonneg hp hp'
      ⟨(clipProb_pos hp hp' 1).le.trans h.1,h.2.trans hp'.le⟩)
  unfold nearKernel kernel
  exact mul_nonneg hZ (exp_pos _).le

theorem nearWeight_nonneg (p r : ℝ) : 0≤nearWeight p r := by unfold nearWeight; positivity

theorem nearDensity_nonneg {p σ : ℝ} (hp : 0<p) (hp' : p<1) (hσ : 0≤σ) (r : ℝ) :
    0≤nearDensity p σ r := mul_nonneg (nearKernel_nonneg hp hp' hσ r) (nearWeight_nonneg _ _)

theorem nearDensity_zero_after_mean {p σ r : ℝ} (hp : 0<p) (hp' : p<1) (hr : p≤r) :
    nearDensity p σ r=0 := by
  have h : clipProb p 1≤p := clipProb_le_mean hp hp' (by norm_num)
  unfold nearDensity nearKernel nearClamp
  rw [max_eq_right (h.trans hr),min_eq_left hr,unitKL_at_mean,mul_zero]
  simp [kernel]

/-- The near continuum integral in the original probability coordinate.
The exact logit substitution reverses orientation and keeps the endpoint. -/
theorem near_continuum_integral_bound {p σ : ℝ} (hp : 0<p) (hp' : p<1) (hσ : 0≤σ) :
    sqrt (2*σ/π)*(∫ r in clipProb p 1..p, nearDensity p σ r) ≤ 3/5 := by
  have hC := nearDensity_continuous hp hp' σ
  have hvCont : Continuous (clipVar p) := by
    have hh : Continuous (clipProb p) := continuous_iff_continuousAt.mpr
      fun t => (clipProb_hasDerivAt hp hp' t).continuousAt
    exact hh.mul (continuous_const.sub hh)
  have hc := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1)
    (fun t _ => clipProb_hasDerivAt hp hp' t) hvCont.neg.continuousOn hC.neg
  have hChange :
      (∫ t in (0:ℝ)..1, nearDensity p σ (clipProb p t)*clipVar p t)
        = ∫ r in clipProb p 1..p, nearDensity p σ r := by
    simp only [Function.comp_apply,Pi.neg_apply,neg_mul_neg,clipProb_zero,
      intervalIntegral.integral_neg] at hc
    rw [←intervalIntegral.integral_symm] at hc
    exact hc
  rw [←hChange,←intervalIntegral.integral_const_mul]
  apply le_trans _ (clip_logit_integral_bound hp hp' hσ)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
  have hT : clipProb p t∈Icc (clipProb p 1) p :=
    ⟨clipProb_anti hp hp' ht.2,clipProb_le_mean hp hp' ht.1⟩
  have hvp := clipVar_pos hp hp' t
  have hWt : nearWeight p (clipProb p t)*clipVar p t=sqrt (clipVar p t) := by
    unfold nearWeight
    rw [nearClamp_eq hT]
    change (sqrt (clipVar p t))⁻¹*clipVar p t=sqrt (clipVar p t)
    field_simp [(sqrt_pos.mpr hvp).ne']
    nlinarith only [sq_sqrt hvp.le]
  have hKt : nearKernel p σ (clipProb p t)=kernel (σ*clipKL p t) := by
    unfold nearKernel clipKL
    rw [nearClamp_eq hT]
  unfold nearDensity
  dsimp only
  rw [hKt]
  calc
    _ = sqrt (2*σ/π)*(kernel (σ*clipKL p t)*(nearWeight p (clipProb p t)*clipVar p t)) := by ring
    _ = _ := by rw [hWt]; ring

#print axioms near_continuum_integral_bound
end SharpKL
