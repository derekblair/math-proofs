import SharpKLOutwardGrid
import SharpKLOutwardLowIntensityTilt

namespace SharpKL
open Real Set MeasureTheory SharpKL.Cover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outward_coarse_grid_receipt :
    16*outwardIntegralInt 0 1 2 98304 196608 32≤5*32*capScale18^2 := by
  decide +kernel

theorem outward_coarse_grid_integral {p σ : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (hτ : σ*p ∈ Icc (3/4:ℝ) (3/2)) :
    (∫ t in (0:ℝ)..1, outwardG p σ (t^2)*jacWeight p (t^2))≤5/16 := by
  have hP : p ∈ Icc (((0:ℕ):ℝ)/((2:ℕ):ℝ)) (((1:ℕ):ℝ)/((2:ℕ):ℝ)) := by
    norm_num
    exact ⟨hp.le,hp'⟩
  have hA : σ*p∈Icc (((98304:ℕ):ℝ)/(tiltScale17:ℝ)) (((196608:ℕ):ℝ)/(tiltScale17:ℝ)) := by
    norm_num [tiltScale17]
    exact hτ
  have hs := outwardIntegralInt_sound (P₀:=0) (P₁:=1) (Q:=2) (A₀:=98304) (A₁:=196608) (N:=32)
    (by decide) (by decide) (by decide) hp (by decide) (by decide) hP hA
  apply hs.trans
  have hR : (16:ℝ)*(outwardIntegralInt 0 1 2 98304 196608 32:ℝ)
      ≤ (5:ℝ)*32*(capScale18:ℝ)^2 := by exact_mod_cast outward_coarse_grid_receipt
  apply (div_le_iff₀ (by norm_num [capScale18])).2
  linarith only [hR]

theorem outward_tau_three_halves_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a)
    (hB : 512≤(n:ℝ)*p) (hτ : a*((n:ℝ)*p)≤3/2) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  by_cases hl : a*((n:ℝ)*p)≤4/5
  · exact outward_small_tau_sharp hn hp hp' ha hB hl
  let B := (n:ℝ)*p
  let σ := a*(n:ℝ)
  let h := jacWeight p
  let J := ∫ t in (0:ℝ)..1, outwardG p σ (t^2)*h (t^2)
  have hBp : 0<B := by dsimp [B]; linarith only [hB]
  have hBa : (512:ℝ)≤B := hB
  have hτL : 3/4≤a*B := by have h : (4/5:ℝ)≤a*B := le_of_not_ge hl; linarith only [h]
  have hτU : a*B≤3/2 := hτ
  have hσeq : σ*p=a*B := by dsimp [σ,B]; ring
  have hJ : J≤5/16 := outward_coarse_grid_integral hp hp' ⟨hσeq.ge.trans' hτL,hσeq.le.trans hτU⟩
  have hC := outward_lattice_to_continuum hn hp hp' ha
    (Y:=1) (⟨by norm_num,le_rfl⟩ : (1:ℝ)∈Icc (0:ℝ) 1) (by norm_num)
  dsimp only at hC
  have hBase : 2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤
      2*sqrt a*tailKernel (outwardZ p σ 0) +
        sqrt (2*a*B/π)*(2*J+(2*sqrt (1/B))*((2*h 1-1)*exp (-1))) := by
    apply hC.trans
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (min_le_left _ _))
      (show 0≤sqrt (2*a*B/π) by positivity))
  have hPeak : exp (-1:ℝ)≤3/8 := by
    rw [exp_neg]
    apply (inv_le_iff_one_le_mul₀ (exp_pos _)).2
    linarith only [exp_one_gt_d9]
  have hT : tailKernel (outwardZ p σ 0)≤3/8 := by
    unfold tailKernel
    split
    · exact (kernel_peak _).trans hPeak
    · exact hPeak
  have hA : a≤3/1024 := by
    have hh := mul_le_mul_of_nonneg_left hBa ha
    linarith only [hh,hτU]
  have hA' : 2*sqrt a≤11/100 := by
    have hr : sqrt a≤11/200 := by
      apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
      rw [←pow_two (sqrt a),←pow_two (11/200:ℝ),sq_sqrt ha]
      exact hA.trans (by norm_num)
    linarith only [hr]
  have hAtom : 2*sqrt a*tailKernel (outwardZ p σ 0)≤33/800 := by
    exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hA' (by norm_num : (0:ℝ)≤3/8)).trans_eq (by norm_num))
  have hRoot : sqrt (2*a*B/π)≤1 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←pow_two (sqrt _),sq_sqrt (by positivity)]
    apply (div_le_iff₀ pi_pos).2
    linarith only [hτU,Real.pi_gt_three]
  have hMesh : 2*sqrt (1/B)≤9/100 := by
    have hr : sqrt (1/B)≤9/200 := by
      apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
      rw [←pow_two (sqrt _),←pow_two (9/200:ℝ),sq_sqrt (by positivity)]
      apply (div_le_iff₀ hBp).2
      nlinarith only [hBa]
    linarith only [hr]
  have hH : h 1≤57/40 := by
    have hb := jacWeight_box (y:=1) (y₁:=1) hp.le hp' (by norm_num) (by norm_num) le_rfl le_rfl
    change jacWeight p 1≤jacWeight (1/2) 1 at hb
    apply hb.trans
    unfold jacWeight
    norm_num only [mul_one,show (1:ℝ)-1/2=1/2 by norm_num]
    rw [←sqrt_inv]
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←pow_two (sqrt _),←pow_two (57/40:ℝ),sq_sqrt (by positivity)]
    norm_num
  have hV : (2*h 1-1)*exp (-1)≤(37/20)*(3/8) := by
    have h0 : 2*h 1-1≤37/20 := by linarith only [hH]
    exact (mul_le_mul_of_nonneg_right h0 (exp_pos (-1)).le).trans
      (mul_le_mul_of_nonneg_left hPeak (by norm_num))
  have hE : (2*sqrt (1/B))*((2*h 1-1)*exp (-1))≤1/16 := by
    exact (mul_le_mul_of_nonneg_left hV (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hMesh (by norm_num : (0:ℝ)≤(37/20)*(3/8))).trans (by norm_num))
  have hC' : 2*J+(2*sqrt (1/B))*((2*h 1-1)*exp (-1))≤11/16 := by linarith only [hJ,hE]
  apply hBase.trans
  calc
    _ ≤ 33/800 + sqrt (2*a*B/π)*(11/16) :=
      add_le_add hAtom (mul_le_mul_of_nonneg_left hC' (by positivity))
    _ ≤ 33/800 +1*(11/16) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hRoot (by norm_num : (0:ℝ)≤11/16))
    _ ≤ 2/exp 1 := by
      apply (le_div_iff₀ (exp_pos _)).2
      linarith only [Real.exp_one_lt_d9]

#print axioms outward_coarse_grid_receipt
#print axioms outward_coarse_grid_integral
#print axioms outward_tau_three_halves_sharp
end SharpKL
