import SharpKLInwardHighTilt
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpKL
open Real Set MeasureTheory

theorem inward_order_scaled_mesh_budget {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (ha : 0≤a) (ha' : a≤1) (hB : 256≤(n:ℝ)*p) :
    sqrt (2*(a*(n:ℝ))/π) * (1/(n:ℝ)) *
      (2*(sqrt (((p/2)*exp (-1))))⁻¹*exp (-1))≤86/1000 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hV : 0<(p/2)*exp (-1) := by positivity
  have hExp : (2718/1000:ℝ)≤exp 1 := by linarith only [exp_one_gt_d9]
  have hPi : (314/100:ℝ)≤π := by linarith only [Real.pi_gt_d2]
  have hSquare : (sqrt (2*(a*(n:ℝ))/π)*(1/(n:ℝ))*
      (2*(sqrt (((p/2)*exp (-1))))⁻¹*exp (-1)))^2 ≤
      (16:ℝ)/((314/100)*(2718/1000)*256) := by
    simp only [mul_pow,div_pow,inv_pow,one_pow,sq_sqrt (by positivity : 0≤2*(a*(n:ℝ))/π),
      sq_sqrt hV.le]
    have hDen : (314/100:ℝ)*(2718/1000)*256≤π*exp 1*((n:ℝ)*p) := by
      apply mul_le_mul _ hB (by norm_num) (by positivity)
      exact mul_le_mul hPi hExp (by norm_num) pi_pos.le
    have hInv : (((p/2)*exp (-1)))⁻¹ ≤ 2*exp 1/p := by
      apply le_of_eq
      rw [exp_neg]
      field_simp [hp.ne',(exp_pos (1:ℝ)).ne']
    have heq : (2*(a*(n:ℝ))/π)*(1/(n:ℝ)^2)*
        ((2:ℝ)^2*(2*exp 1/p)*exp (-1)^2) = 16*a/(π*exp 1*((n:ℝ)*p)) := by
      rw [exp_neg]
      field_simp [hnR.ne',hp.ne',pi_pos.ne',(exp_pos (1:ℝ)).ne']
      ring
    calc
      _ ≤ (2*(a*(n:ℝ))/π)*(1/(n:ℝ)^2)*
        ((2:ℝ)^2*(2*exp 1/p)*exp (-1)^2) := by
        gcongr
      _ = _ := heq
      _ ≤ 16/((314/100)*(2718/1000)*256) :=
        div_le_div₀ (show (0:ℝ)≤16 by norm_num)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha' (show (0:ℝ)≤16 by norm_num))
          (by norm_num) hDen
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  rw [←pow_two,←pow_two (86/1000:ℝ)]
  exact hSquare.trans (by norm_num)


/-- Assemble a high-tilt clip once its continuum, variance and far rate
are verified. -/
theorem inward_order_high_assemble {n : ℕ} (hn : 0<n) {p a T : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1)
    (hN : 1024≤n) (hMass : 256≤(n:ℝ)*p) (hσ : 288≤a*(n:ℝ)) (hT : 0≤T)
    (hRate : (13/400:ℝ)≤unitUpperKL p (inwardClipProb p T))
    (hV : (p/2)*exp (-1)≤clipVar (1-p) T)
    (hI : (∫ t in (0:ℝ)..T, sqrt (2*(a*(n:ℝ))/π)*
        sqrt (clipVar (1-p) t)*kernel ((a*(n:ℝ))*clipKL (1-p) t))≤3/5) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hp1 : p<1 := by linarith only [hp']
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  have hbh : 1/2≤1-p := by linarith only [hp']
  have hR := inwardClip_mem hp hp1 hT
  have hF := inward_far_counts_bound hN hp hp1 ha
    (show inwardClipProb p T∈Icc (0:ℝ) 1 from ⟨hp.le.trans hR.1,hR.2⟩) hσ hRate
  have hv0 : 0<(p/2)*exp (-1) := by positivity
  have hP := inward_reflected_near_transfer hn hbh hb1 ha hT hv0
    (fun _ hr => inward_near_variance_lower hp hp' hr hV)
  rw [near_continuum_subst hb hb1 hT] at hP
  have hM := inward_order_scaled_mesh_budget hn hp ha ha' hMass
  have hEq := inward_high_partition (a:=a) hn hp hp1 hT
  dsimp only at hEq
  rw [hEq]
  change 2*sqrt a*inwardFarMass n p a (inwardClipProb p T)+
    2*sqrt a*inwardReflectedNearMass n (1-p) a T≤_
  have hC : (735/1000:ℝ)<2/exp 1 := by
    apply (lt_div_iff₀ (exp_pos _)).2
    linarith only [exp_one_lt_d9]
  linarith only [hF,hP,hM,hI,hC]

theorem inward_order_high_sample_tilt {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1)
    (hN : 1024≤n) (hMass : 256≤(n:ℝ)*p) (hσ : 288≤a*(n:ℝ)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  have hσ0 : 0≤a*(n:ℝ) := by positivity
  by_cases hq : p≤1/4
  · have hT := inwardHalfTime_nonneg hp hp'
    have hE : inwardClipProb p (inwardHalfTime p)=1/2 := by
      unfold inwardClipProb
      rw [clipProb_at_inwardHalfTime hp (by linarith only [hp'])]
      norm_num
    have hRate : (13/400:ℝ)≤unitUpperKL p (inwardClipProb p (inwardHalfTime p)) := by
      rw [hE]
      exact (by norm_num : (13/400:ℝ)≤1/8).trans (inward_half_clip_rate hp hq)
    have hV0 := inward_clip_var_lower_to_half hp hp' hT le_rfl
    have hv : (p/2)*exp (-1)≤clipVar (1-p) (inwardHalfTime p) := by
      have h := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (show (-1:ℝ)≤0 by norm_num))
        (show 0≤p/2 by positivity)
      exact h.trans (by simpa only [mul_one] using hV0)
    exact inward_order_high_assemble hn hp hp' ha ha' hN hMass hσ hT hRate hv
      ((inward_logit_integral_to_half hp hp' hσ0).trans (by norm_num))
  · exact inward_order_high_assemble hn hp hp' ha ha' hN hMass hσ (show (0:ℝ)≤1 by norm_num)
      (inward_logit_clip_rate (le_of_not_ge hq) hp')
      (inward_clip_var_exp_lower hp hp' (show (0:ℝ)≤1 by norm_num))
      (clip_logit_integral_bound hb hb1 hσ0)

#print axioms inward_order_high_sample_tilt

end SharpKL
