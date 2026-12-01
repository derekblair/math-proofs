import SharpKLOutwardBox
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SharpKL
open Real Set MeasureTheory

private theorem jacWeight_linear {p y : ℝ} (hp : 0≤p) (hp' : p≤1/2)
    (hy : y∈Icc (0:ℝ) 1) : jacWeight p y≤1+y/2 := by
  apply (jacWeight_box hp hp' (by norm_num) hy.1 le_rfl hy.2).trans
  have hA : 0<1-y/2 := by linarith only [hy.2]
  have h2 : y^2≤y := by nlinarith only [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  have h3 : y^3≤y := by
    have h := mul_le_mul_of_nonneg_right h2 hy.1
    nlinarith only [h,h2]
  unfold jacWeight
  rw [show (1:ℝ)/2*y=y/2 by ring]
  apply (inv_le_iff_one_le_mul₀ (sqrt_pos.mpr hA)).2
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (by linarith only [hy.1]) (sqrt_nonneg _))
  rw [←pow_two,←pow_two,mul_pow,sq_sqrt hA.le]
  nlinarith only [hy.1,h2,h3]

private theorem peak_le_three_eighths : exp (-1:ℝ)≤3/8 := by
  rw [exp_neg]
  apply (inv_le_iff_one_le_mul₀ (exp_pos _)).2
  linarith only [exp_one_gt_d9]

private theorem outwardSimpleIntegral {p : ℝ} (hp : 0<p) (hp' : p≤1/2) (σ : ℝ) :
    (∫ t in (0:ℝ)..1, outwardG p σ (t^2)*jacWeight p (t^2)) ≤ 7/16 := by
  have hp1 : p<1 := by linarith only [hp']
  have hz : Continuous (outwardZ p σ) := by
    unfold outwardZ
    exact continuous_const.mul ((unitLowerKL_continuous p).comp (continuous_const.mul continuous_id))
  have hg : Continuous (outwardG p σ) :=
    (show Continuous kernel by unfold kernel; fun_prop).comp hz
  have hf : ContinuousOn (fun t : ℝ => outwardG p σ (t^2)*jacWeight p (t^2)) (Icc 0 1) := by
    apply (hg.continuousOn.mul (jacWeight_continuousOn hp.le hp1)).comp
      (by fun_prop : ContinuousOn (fun t : ℝ => t^2) (Icc 0 1))
    intro t ht
    exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ ht.1 ht.2 2⟩
  let M := fun t : ℝ => 3/8+(3/16)*t^2
  have hMC : Continuous M := by unfold M; fun_prop
  have hI : (∫ t in (0:ℝ)..1, outwardG p σ (t^2)*jacWeight p (t^2)) ≤ ∫ t in (0:ℝ)..1,M t := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hf.intervalIntegrable_of_Icc (by norm_num)) (hMC.intervalIntegrable _ _)
    intro t ht
    have hT : t^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ ht.1 ht.2 2⟩
    have hK : outwardG p σ (t^2)≤3/8 := (kernel_peak _).trans peak_le_three_eighths
    have h := mul_le_mul hK (jacWeight_linear hp.le hp' hT)
      (jacWeight_nonneg _ _) (by norm_num : (0:ℝ)≤3/8)
    exact h.trans_eq (by dsimp [M]; ring)
  apply hI.trans_eq
  unfold M
  have hConst : IntervalIntegrable (fun _ : ℝ => (3/8:ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hPolyC : Continuous (fun t : ℝ => (3/16:ℝ)*t^2) := by fun_prop
  rw [intervalIntegral.integral_add hConst (hPolyC.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
  norm_num [smul_eq_mul]

private theorem sqrt_le_of_nonneg_sq {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (h : x≤y^2) :
    sqrt x≤y := by
  apply nonneg_le_nonneg_of_sq_le_sq hy
  rw [←pow_two,←pow_two,sq_sqrt hx]
  exact h

/-- All-order analytical outward regime at intensity ≥512 and normalized
tilt τ≤4/5. It uses no finite grid or computed numerical certificate. -/
theorem outward_small_tau_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a)
    (hB : 512≤(n:ℝ)*p) (hτ : a*((n:ℝ)*p)≤4/5) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  let B := (n:ℝ)*p
  let σ := a*(n:ℝ)
  let h := jacWeight p
  let J := ∫ t in (0:ℝ)..1, outwardG p σ (t^2)*h (t^2)
  have hBp : 0<B := by dsimp [B]; linarith only [hB]
  have hBa : (512:ℝ)≤B := hB
  have haB : a*B≤4/5 := hτ
  have hC := outward_lattice_to_continuum hn hp hp' ha
    (Y:=1) (⟨by norm_num,le_rfl⟩ : (1:ℝ)∈Icc (0:ℝ) 1) (by norm_num)
  dsimp only at hC
  have hBase : 2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤
      2*sqrt a*tailKernel (outwardZ p σ 0) +
        sqrt (2*a*B/π)*(2*J+(2*sqrt (1/B))*((2*h 1-1)*exp (-1))) := by
    apply hC.trans
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (min_le_left _ _))
      (show 0≤sqrt (2*a*B/π) by positivity))
  have hA : a≤1/640 := by
    have hh := mul_le_mul_of_nonneg_left hBa ha
    linarith only [hh,haB]
  have hA' : 2*sqrt a≤2/25 := by
    have hh := sqrt_le_of_nonneg_sq ha (show (0:ℝ)≤1/25 by norm_num)
      (hA.trans (by norm_num))
    linarith only [hh]
  have hT : tailKernel (outwardZ p σ 0)≤3/8 := by
    unfold tailKernel
    split
    · exact (kernel_peak _).trans peak_le_three_eighths
    · exact peak_le_three_eighths
  have hAtom : 2*sqrt a*tailKernel (outwardZ p σ 0)≤3/100 := by
    exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hA' (by norm_num : (0:ℝ)≤3/8)).trans_eq (by norm_num))
  have hS : sqrt (2*a*B/π)≤11/15 := by
    apply sqrt_le_of_nonneg_sq (by positivity) (by norm_num)
    apply (div_le_iff₀ pi_pos).2
    nlinarith only [haB,Real.pi_gt_three]
  have hW : 2*sqrt (1/B)≤1/10 := by
    have hR : 1/B≤(1/20:ℝ)^2 := (div_le_iff₀ hBp).2 (by nlinarith only [hBa])
    have hS := sqrt_le_of_nonneg_sq (by positivity) (by norm_num) hR
    linarith only [hS]
  have h1 : h 1≤3/2 := by
    have hh := jacWeight_linear hp.le hp' (show (1:ℝ)∈Icc (0:ℝ) 1 from ⟨by norm_num,le_rfl⟩)
    norm_num at hh
    exact hh
  have hV : (2*h 1-1)*exp (-1)≤3/4 := by
    have hi : 2*h 1-1≤2 := by linarith only [h1]
    have hC := mul_le_mul_of_nonneg_right hi (exp_pos (-1)).le
    linarith only [hC,peak_le_three_eighths]
  have hError : (2*sqrt (1/B))*((2*h 1-1)*exp (-1))≤3/40 := by
    have h1 := mul_le_mul_of_nonneg_left hV (show 0≤2*sqrt (1/B) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hW (show (0:ℝ)≤3/4 by norm_num)
    linarith only [h1,h2]
  have hJ : J≤7/16 := outwardSimpleIntegral hp hp' σ
  have hInside : 2*J+(2*sqrt (1/B))*((2*h 1-1)*exp (-1))≤19/20 := by
    linarith only [hJ,hError]
  apply hBase.trans
  calc
    _ ≤ 3/100 + sqrt (2*a*B/π)*(19/20) :=
      add_le_add hAtom (mul_le_mul_of_nonneg_left hInside (by positivity))
    _ ≤ 3/100 +(11/15)*(19/20) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hS (show (0:ℝ)≤19/20 by norm_num))
    _ ≤ 2/exp 1 := by
      apply (le_div_iff₀ (exp_pos _)).2
      linarith only [Real.exp_one_lt_d9]

#print axioms outward_small_tau_sharp
end SharpKL
