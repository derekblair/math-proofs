import Mathlib.Analysis.Real.Pi.Bounds
import SharpKLOutwardFarCounts
import SharpKLInwardTree11

namespace SharpKL
open Real Set
open scoped BigOperators

theorem fitted_mass_sum_pi {n : ℕ} (hn : 0<n) :
    (∑ k ∈ Finset.range (n+1), fittedMass n k)≤2+4*sqrt ((n:ℝ)/2)/sqrt π := by
  let m := n/2
  have hm : 2*m≤n := by dsimp [m]; omega
  have he : m+1+(n-m)=n+1 := by dsimp [m]; omega
  rw [←he,Finset.sum_range_add]
  have hr : (∑ k ∈ Finset.range (n-m), fittedMass n (m+1+k)) =
      ∑ k ∈ Finset.range (n-m), fittedMass n k := by
    rw [←Finset.sum_range_reflect (fun k => fittedMass n (m+1+k)) (n-m)]
    apply Finset.sum_congr rfl
    intro k hk
    have hkr := Finset.mem_range.mp hk
    have hEq : m+1+(n-m-1-k)=n-k := by omega
    rw [hEq,fitted_mass_reflect (by omega : k≤n)]
  rw [hr]
  have hb : (∑ k ∈ Finset.range (n-m), fittedMass n k) ≤
      ∑ k ∈ Finset.range (m+1), fittedMass n k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.range_mono
      dsimp [m]; omega
    · intro k _ _
      unfold fittedMass
      positivity
  have hc := fitted_mass_prefix_pi hn hm
  have hmr : (m:ℝ)≤(n:ℝ)/2 := by
    have h := (show (2:ℝ)*(m:ℝ)≤n by exact_mod_cast hm)
    linarith only [h]
  have hrt := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hmr) (show 0≤(4:ℝ) by norm_num)) (sqrt_nonneg π)
  nlinarith only [hb,hc,hrt, show (4:ℝ)*sqrt (m:ℝ)/sqrt π=2*(2*sqrt (m:ℝ)/sqrt π) by ring]

theorem fitted_mass_sum_large_n {n : ℕ} (hn : 1024≤n) :
    (∑ k ∈ Finset.range (n+1), fittedMass n k)≤(133/80:ℝ)*sqrt (n:ℝ) := by
  have hnN : 0<n := by omega
  have hN : (1024:ℝ)≤n := by exact_mod_cast hn
  have hs := sqrt_le_sqrt hN
  rw [show sqrt (1024:ℝ)=32 by
    rw [show (1024:ℝ)=32^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hs
  have hpi : (157:ℝ)/50≤π := by linarith only [Real.pi_gt_d2]
  have hroot : (4:ℝ)*sqrt (1/2)/sqrt π≤8/5 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num : (0:ℝ)≤8/5)
    rw [←pow_two,←pow_two,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2),
      Real.sq_sqrt Real.pi_pos.le]
    apply (div_le_iff₀ Real.pi_pos).2
    linarith only [hpi]
  have hRe : 4*sqrt ((n:ℝ)/2)/sqrt π=(4*sqrt (1/2)/sqrt π)*sqrt (n:ℝ) := by
    rw [show (n:ℝ)/2=(1/2)*(n:ℝ) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤1/2)]
    ring
  have hm := fitted_mass_sum_pi hnN
  rw [hRe] at hm
  have hx := mul_le_mul_of_nonneg_right hroot (sqrt_nonneg (n:ℝ))
  linarith only [hm,hx,hs]

/-- The peak-kernel argument gives a stronger small-tilt cutoff than
the quarter needed for the compact interval. -/
theorem signed_large_n_small_sample_tilt {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) (hσ : a*(n:ℝ)≤9/25) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hn0 : 0<n := by omega
  have hSq := sqrt_le_sqrt hσ
  rw [Real.sqrt_mul ha,show sqrt (9/25:ℝ)=3/5 by
    rw [show (9/25:ℝ)=(3/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hSq
  have ht : sqrt a*((133/80:ℝ)*sqrt (n:ℝ))≤1 := by linarith only [hSq]
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,original_to_fitted hn0 hp hp']
  have hg (k : ℕ) : gatedKernel n k p a≤exp (-1) := by
    unfold gatedKernel
    split
    · exact kernel_peak _
    · positivity
  have hsum : (∑ k ∈ Finset.range (n+1), fittedMass n k*gatedKernel n k p a)≤
      (∑ k ∈ Finset.range (n+1), fittedMass n k)*exp (-1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hg k) (by unfold fittedMass; positivity))
  calc
    _ ≤ (2*sqrt a)*((∑ k ∈ Finset.range (n+1), fittedMass n k)*exp (-1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2*sqrt a)*(((133/80:ℝ)*sqrt (n:ℝ))*exp (-1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fitted_mass_sum_large_n hn) (exp_pos _).le)
        (by positivity)
    _ = (sqrt a*((133/80:ℝ)*sqrt (n:ℝ)))*(2*exp (-1)) := by ring
    _ ≤ 1*(2*exp (-1)) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 2/exp 1 := by rw [Real.exp_neg,div_eq_mul_inv,one_mul]

theorem inward_small_sample_tilt {n : ℕ} {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (hMass : 512≤(n:ℝ)*p)
    (ha : 0≤a) (hσ : a*(n:ℝ)≤9/25) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hh := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg n : (0:ℝ)≤n)
  have hN : (1024:ℝ)≤n := by linarith only [hMass,hh]
  exact signed_large_n_small_sample_tilt (by exact_mod_cast hN) hp (by linarith only [hp']) ha hσ

theorem inward_up_to_large_sample_tilt {n : ℕ} (hn : 0<n) {p a : ℝ}
    (ha : 0≤a) (hp : p∈Icc ((2:ℝ)^(-96:ℤ)) (1/2))
    (hσ : a*(n:ℝ)≤288) (hMass : 512≤(n:ℝ)*p) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  by_cases h : a*(n:ℝ)≤9/25
  · exact inward_small_sample_tilt ((by positivity : 0<(2:ℝ)^(-96:ℤ)).trans_le hp.1)
      hp.2 hMass ha h
  · exact inward_compact_sharp hn ha hp ⟨by linarith only [le_of_not_ge h],hσ⟩ hMass

#print axioms inward_up_to_large_sample_tilt
#print axioms fitted_mass_sum_pi
#print axioms inward_small_sample_tilt
end SharpKL
