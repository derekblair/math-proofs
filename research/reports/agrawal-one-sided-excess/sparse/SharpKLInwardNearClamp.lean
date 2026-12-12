import SharpKLOutwardClipIntegral
import SharpKLInwardHalfIntegral
import SharpKLInwardDrop

namespace SharpKL
open Real Set MeasureTheory

noncomputable def nearClampT (p T r : ℝ) : ℝ := min p (max (clipProb p T) r)

noncomputable def nearWeightT (p T r : ℝ) : ℝ :=
    (sqrt (nearClampT p T r*(1-nearClampT p T r)))⁻¹

noncomputable def nearKernelT (p T σ r : ℝ) : ℝ := kernel (σ*unitKL p (nearClampT p T r))

noncomputable def nearDensityT (p T σ r : ℝ) : ℝ := nearKernelT p T σ r*nearWeightT p T r

theorem nearClampT_mem {p T : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T) (r : ℝ) :
    nearClampT p T r ∈ Icc (clipProb p T) p := by
  have h := clipProb_le_mean hp hp' (t:=T) hT
  unfold nearClampT
  exact ⟨le_min h (le_max_left _ _),min_le_left _ _⟩

theorem nearClampT_eq {p T r : ℝ} (hr : r∈Icc (clipProb p T) p) :
    nearClampT p T r=r := by
  unfold nearClampT
  rw [max_eq_right hr.1,min_eq_right hr.2]

theorem nearClampT_continuous (p T : ℝ) : Continuous (nearClampT p T) := by
  unfold nearClampT
  exact continuous_const.min (continuous_const.max continuous_id)

theorem nearWeightT_continuous {p T : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T) : Continuous (nearWeightT p T) := by
  have hC := nearClampT_continuous p T
  have hV : Continuous (fun r => sqrt (nearClampT p T r*(1-nearClampT p T r))) :=
    continuous_sqrt.comp (hC.mul (continuous_const.sub hC))
  apply hV.inv₀
  intro r
  have hr := nearClampT_mem hp hp' hT r
  exact (sqrt_pos.mpr (mul_pos ((clipProb_pos hp hp' T).trans_le hr.1)
    (sub_pos.mpr (hr.2.trans_lt hp')))).ne'

theorem nearKernelT_continuous (p T σ : ℝ) : Continuous (nearKernelT p T σ) := by
  have hK : Continuous kernel := by unfold kernel; fun_prop
  exact hK.comp (continuous_const.mul ((unitKL_continuous p).comp (nearClampT_continuous p T)))

theorem nearDensityT_continuous {p T : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T) (σ : ℝ) :
    Continuous (nearDensityT p T σ) := (nearKernelT_continuous p T σ).mul (nearWeightT_continuous hp hp' hT)

theorem nearKernelT_nonneg {p T σ : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T) (hσ : 0≤σ) (r : ℝ) :
    0≤nearKernelT p T σ r := by
  have h := nearClampT_mem hp hp' hT r
  have hZ : 0≤σ*unitKL p (nearClampT p T r) :=
    mul_nonneg hσ (unitKL_nonneg hp hp'
      ⟨(clipProb_pos hp hp' T).le.trans h.1,h.2.trans hp'.le⟩)
  unfold nearKernelT kernel
  exact mul_nonneg hZ (exp_pos _).le

theorem nearWeightT_nonneg (p T r : ℝ) : 0≤nearWeightT p T r := by unfold nearWeightT; positivity

theorem nearDensityT_nonneg {p T σ : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T) (hσ : 0≤σ) (r : ℝ) :
    0≤nearDensityT p T σ r := mul_nonneg (nearKernelT_nonneg hp hp' hT hσ r) (nearWeightT_nonneg _ _ _)

theorem nearDensityT_zero_after_mean {p T σ r : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T) (hr : p≤r) :
    nearDensityT p T σ r=0 := by
  have h : clipProb p T≤p := clipProb_le_mean hp hp' hT
  unfold nearDensityT nearKernelT nearClampT
  rw [max_eq_right (h.trans hr),min_eq_left hr,unitKL_at_mean,mul_zero]
  simp [kernel]

/-- The near continuum integral in the original probability coordinate.
The exact logit substitution reverses orientation and keeps the endpoint. -/
theorem near_continuum_subst {p T σ : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T) :
    sqrt (2*σ/π)*(∫ r in clipProb p T..p, nearDensityT p T σ r) = (∫ t in (0:ℝ)..T, sqrt (2*σ/π)*sqrt (clipVar p t)*kernel (σ*clipKL p t)) := by
  have hC := nearDensityT_continuous hp hp' hT σ
  have hvCont : Continuous (clipVar p) := by
    have hh : Continuous (clipProb p) := continuous_iff_continuousAt.mpr
      fun t => (clipProb_hasDerivAt hp hp' t).continuousAt
    exact hh.mul (continuous_const.sub hh)
  have hc := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=T)
    (fun t _ => clipProb_hasDerivAt hp hp' t) hvCont.neg.continuousOn hC.neg
  have hChange :
      (∫ t in (0:ℝ)..T, nearDensityT p T σ (clipProb p t)*clipVar p t)
        = ∫ r in clipProb p T..p, nearDensityT p T σ r := by
    simp only [Function.comp_apply,Pi.neg_apply,neg_mul_neg,clipProb_zero,
      intervalIntegral.integral_neg] at hc
    rw [←intervalIntegral.integral_symm] at hc
    exact hc
  rw [←hChange,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  have hObs : clipProb p t∈Icc (clipProb p T) p :=
    ⟨clipProb_anti hp hp' ht.2,clipProb_le_mean hp hp' ht.1⟩
  have hvp := clipVar_pos hp hp' t
  have hWt : nearWeightT p T (clipProb p t)*clipVar p t=sqrt (clipVar p t) := by
    unfold nearWeightT
    rw [nearClampT_eq hObs]
    change (sqrt (clipVar p t))⁻¹*clipVar p t=sqrt (clipVar p t)
    field_simp [(sqrt_pos.mpr hvp).ne']
    nlinarith only [sq_sqrt hvp.le]
  have hKt : nearKernelT p T σ (clipProb p t)=kernel (σ*clipKL p t) := by
    unfold nearKernelT clipKL
    rw [nearClampT_eq hObs]
  unfold nearDensityT
  dsimp only
  rw [hKt]
  calc
    _ = sqrt (2*σ/π)*(kernel (σ*clipKL p t)*(nearWeightT p T (clipProb p t)*clipVar p t)) := by ring
    _ = _ := by rw [hWt]; ring

#print axioms near_continuum_subst
end SharpKL
