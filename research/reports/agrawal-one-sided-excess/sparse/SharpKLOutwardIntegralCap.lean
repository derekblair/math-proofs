import SharpKLOutwardBox
import SharpKLIntegralGrid

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

noncomputable def cellL (N j : ℕ) : ℝ := ((j:ℝ)/(N:ℝ))^2

noncomputable def cellR (N j : ℕ) : ℝ := (((j+1:ℕ):ℝ)/(N:ℝ))^2

/-- Transfer finite directed scalar caps to the outward continuum integral
on an entire probability × tilt box, including first-row p₀=0. -/
theorem outward_integral_upper_from_caps {N : ℕ} {p₀ p₁ p τ₀ τ₁ σ : ℝ}
    (hN : 0<N) (hp₀ : 0≤p₀) (hp₁ : p₁<1) (hp : p ∈ Icc p₀ p₁) (hpP : 0<p)
    (hτ₀ : 0≤τ₀) (hτ : σ*p ∈ Icc τ₀ τ₁)
    (K W : ℕ → ℝ)
    (hK : ∀ j<N, ∀ z ∈ Icc (τ₀*outwardShapeClosed p₀ (cellR N j))
      (τ₁*outwardShapeClosed p₁ (cellL N j)), kernel z≤K j)
    (hW : ∀ j<N, jacWeight p₁ (cellR N j)≤W j) :
    (∫ t in (0:ℝ)..1, outwardG p σ (t^2)*jacWeight p (t^2))
      ≤ ∑ j ∈ Finset.range N, (1/(N:ℝ))*(K j*W j) := by
  have hp' : p<1 := hp.2.trans_lt hp₁
  have hNreal : (0:ℝ)<N := by exact_mod_cast hN
  have hD : Continuous (outwardZ p σ) := by
    unfold outwardZ
    exact continuous_const.mul ((unitLowerKL_continuous p).comp (continuous_const.mul continuous_id))
  have hG : Continuous (outwardG p σ) := (show Continuous kernel by unfold kernel; fun_prop).comp hD
  have hH : ContinuousOn (jacWeight p) (Icc (0:ℝ) 1) := jacWeight_continuousOn hpP.le hp'
  have hc :
      ContinuousOn (fun t : ℝ => outwardG p σ (t^2)*jacWeight p (t^2)) (Icc 0 1) := by
    apply (hG.continuousOn.mul hH).comp
      (by fun_prop : ContinuousOn (fun t : ℝ => t^2) (Icc 0 1))
    intro t ht
    exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ ht.1 ht.2 2⟩
  apply unit_integral_upper_mesh hN hc (fun j => K j*W j)
  intro j hj t ht
  have hJ : (((j+1:ℕ):ℝ)/(N:ℝ))≤1 := (div_le_one hNreal).2 (by exact_mod_cast hj)
  have ht0 : 0≤t := (by positivity : 0≤(j:ℝ)/(N:ℝ)).trans ht.1
  have hL : 0≤cellL N j := by unfold cellL; positivity
  have hR : cellR N j≤1 := by
    unfold cellR
    simpa using pow_le_pow_left₀ (by positivity) hJ 2
  have hy : t^2 ∈ Icc (cellL N j) (cellR N j) := by
    refine ⟨?_,?_⟩
    · exact pow_le_pow_left₀ (by positivity) ht.1 2
    · exact pow_le_pow_left₀ ht0 ht.2 2
  have hyU : t^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,hy.2.trans hR⟩
  have hZ := outwardZ_shape hpP hp' hyU (σ:=σ)
  have hE := outward_score_box hp₀ hp₁ hp hL hR hy hτ₀ hτ
  have hZS : outwardZ p σ (t^2)=σ*p*outwardShapeClosed p (t^2) := by
    simpa only [outwardShapeClosed,ite_eq_right hpP.ne'] using hZ
  rw [←hZS] at hE
  have hK' : outwardG p σ (t^2)≤K j := hK j hj _ hE
  have hH' := (jacWeight_box hpP.le hp.2 hp₁ (sq_nonneg t) hy.2 hR).trans (hW j hj)
  have hZ0 : 0≤outwardZ p σ (t^2) := by
    rw [hZ]
    exact mul_nonneg (hτ₀.trans hτ.1)
      (by simpa only [outwardShapeClosed,ite_eq_right hpP.ne'] using
        outwardShapeClosed_nonneg hpP.le hp' hyU)
  have hG0 : 0≤outwardG p σ (t^2) := by unfold outwardG kernel; positivity
  exact mul_le_mul hK' hH' (jacWeight_nonneg _ _) (hG0.trans hK')

#print axioms outward_integral_upper_from_caps
end SharpKL
