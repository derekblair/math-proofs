import SharpKLUnimodalMesh
import SharpKLBinomialTilt
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace SharpKL
open Real Set

/-- Binomial KL per trial, in a form continuous at both Bernoulli endpoints. -/
noncomputable def unitKL (p r : ℝ) : ℝ :=
    r*log r+(1-r)*log (1-r)-r*log p-(1-r)*log (1-p)

theorem unitKL_continuous (p : ℝ) : Continuous (unitKL p) := by
  unfold unitKL
  have hc : Continuous (fun r : ℝ => 1-r) := by fun_prop
  exact ((Real.continuous_mul_log.add (Real.continuous_mul_log.comp hc)).sub
    (continuous_id.mul continuous_const)).sub (hc.mul continuous_const)

theorem unitKL_at_mean (p : ℝ) : unitKL p p=0 := by unfold unitKL; ring

theorem unitKL_obs {n k : ℕ} (hn : 0<n) (hk : k≤n) (p : ℝ) :
    (n:ℝ)*unitKL p ((k:ℝ)/(n:ℝ))=binScore n k p := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hA : 1-(k:ℝ)/(n:ℝ)=((n-k:ℕ):ℝ)/(n:ℝ) := by
    rw [Nat.cast_sub hk]
    field_simp [hnR.ne']
  have hB : (n:ℝ)*((k:ℝ)/(n:ℝ))=(k:ℝ) := by field_simp [hnR.ne']
  have hC : (n:ℝ)*(((n-k:ℕ):ℝ)/(n:ℝ))=((n-k:ℕ):ℝ) := by field_simp [hnR.ne']
  unfold unitKL binScore scoreFun
  rw [hA]
  calc
    _ = ((n:ℝ)*((k:ℝ)/(n:ℝ)))*log ((k:ℝ)/(n:ℝ))+
        ((n:ℝ)*(((n-k:ℕ):ℝ)/(n:ℝ)))*log (((n-k:ℕ):ℝ)/(n:ℝ))-
        ((n:ℝ)*((k:ℝ)/(n:ℝ)))*log p-
        ((n:ℝ)*(((n-k:ℕ):ℝ)/(n:ℝ)))*log (1-p) := by ring
    _ = _ := by rw [hB,hC]

theorem unitKL_hasDerivAt (p : ℝ) {r : ℝ} (hr : 0<r) (hr' : r<1) :
    HasDerivAt (unitKL p) (log r-log (1-r)-log p+log (1-p)) r := by
  have h₁ := Real.hasDerivAt_mul_log hr.ne'
  have hR := (hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)
  have h₂ := (Real.hasDerivAt_mul_log (sub_pos.mpr hr').ne').comp r hR
  have h := ((h₁.add h₂).sub ((hasDerivAt_id r).mul_const (log p))).sub
    (hR.mul_const (log (1-p)))
  convert h using 1
  · rfl
  · ring

theorem unitKL_mono {p : ℝ} (hp : 0<p) (hp' : p<1) :
    MonotoneOn (unitKL p) (Icc p 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (unitKL_continuous p).continuousOn
  · intro r hr
    rw [interior_Icc] at hr
    exact (unitKL_hasDerivAt p (hp.trans hr.1) hr.2).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    rw [(unitKL_hasDerivAt p (hp.trans hr.1) hr.2).deriv]
    have h₁ := Real.log_le_log hp hr.1.le
    have h₂ := Real.log_le_log (sub_pos.mpr hr.2) (sub_le_sub_left hr.1.le 1)
    linarith only [h₁,h₂]

theorem unitKL_antitone {p : ℝ} (hp : 0<p) (hp' : p<1) :
    AntitoneOn (unitKL p) (Icc 0 p) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (unitKL_continuous p).continuousOn
  · intro r hr
    rw [interior_Icc] at hr
    exact (unitKL_hasDerivAt p hr.1 (hr.2.trans hp')).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    rw [(unitKL_hasDerivAt p hr.1 (hr.2.trans hp')).deriv]
    have h₁ := Real.log_le_log hr.1 hr.2.le
    have h₂ := Real.log_le_log (sub_pos.mpr hp') (sub_le_sub_left hr.2.le 1)
    linarith only [h₁,h₂]

theorem unitKL_nonneg {p r : ℝ} (hp : 0<p) (hp' : p<1) (hr : r ∈ Icc (0:ℝ) 1) :
    0≤unitKL p r := by
  rcases le_total p r with h|h
  · have hh := unitKL_mono hp hp' (show p ∈ Icc p 1 from ⟨le_rfl,hp'.le⟩) ⟨h,hr.2⟩ h
    rwa [unitKL_at_mean] at hh
  · have hh := unitKL_antitone hp hp' (show r ∈ Icc 0 p from ⟨hr.1,h⟩) ⟨hp.le,le_rfl⟩ h
    rwa [unitKL_at_mean] at hh

#print axioms unitKL_obs
#print axioms unitKL_mono
#print axioms unitKL_antitone
#print axioms unitKL_nonneg
end SharpKL
