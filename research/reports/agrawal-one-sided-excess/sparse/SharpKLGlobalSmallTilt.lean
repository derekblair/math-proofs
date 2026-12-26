import SharpKLSmallTilt
import SharpKLStirlingMode
import SharpKLTelescoping
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpKL
open Real
open scoped BigOperators

private theorem fitted_reflect {n k : ℕ} (hk : k ≤ n) :
    fittedMass n (n-k) = fittedMass n k := by
  unfold fittedMass
  rw [Nat.choose_symm hk, show n-(n-k)=k by omega]
  ring

private theorem fitted_half {n k : ℕ} (hk : 0<k) (hkn : 2*k≤n) :
    fittedMass n k ≤ (1:ℝ)/sqrt (2*(k:ℝ)) := by
  let l := n-k
  have he : k+l=n := by dsimp [l]; omega
  have hl : 0<l := by dsimp [l]; omega
  have hnl : n≤2*l := by dsimp [l]; omega
  have hs := fitted_stirling_mul hk hl
  rw [he] at hs
  have hpi : (2:ℝ)≤π := by linarith [Real.pi_gt_three]
  have hR : (n:ℝ)≤2*(l:ℝ) := by exact_mod_cast hnl
  have hrad : (2:ℝ)*(n:ℝ)≤(2*(l:ℝ))*π := by
    calc
      _ ≤ (2*(l:ℝ))*2 := by linarith only [hR]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpi (by positivity)
  have hr := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_mul (by positivity : (0:ℝ)≤2*(l:ℝ))] at hr
  have hL : (0:ℝ)<l := by exact_mod_cast hl
  have hK : (0:ℝ)<k := by exact_mod_cast hk
  apply (le_div_iff₀ (show 0<sqrt (2*(k:ℝ)) by positivity)).2
  apply le_of_mul_le_mul_right _ (show 0<sqrt (2*(l:ℝ))*sqrt π by positivity)
  calc
    _ = fittedMass n k*(sqrt (2*(k:ℝ))*sqrt (2*(l:ℝ)))*sqrt π := by ring
    _ ≤ _ := by simpa only [one_mul] using hs.trans hr

private theorem sum_fitted_half {n m : ℕ} (hn : 0<n) (hm : 2*m≤n) :
    (∑ k ∈ Finset.range (m+1), fittedMass n k) ≤ 1+sqrt (n:ℝ) := by
  rw [Finset.sum_range_succ']
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have h0 : fittedMass n 0 = 1 := by simp [fittedMass, hnR.ne']
  rw [h0]
  have hS : (0:ℝ)<sqrt 2 := by positivity
  have hsum : (∑ k ∈ Finset.range m, fittedMass n (k+1)) ≤
      (∑ k ∈ Finset.range m, (1:ℝ)/sqrt (((k+1):ℕ):ℝ))/sqrt 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    have hkm := Finset.mem_range.mp hk
    have h := fitted_half (n:=n) (k:=k+1) (by omega) (by omega)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at h
    exact h.trans (by rw [div_div, mul_comm])
  have hb := (div_le_div_of_nonneg_right (sum_inv_sqrt_le m) hS.le)
  have hcast : (2:ℝ)*(m:ℝ)≤n := by exact_mod_cast hm
  have hprod := Real.sqrt_le_sqrt hcast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at hprod
  have hrew : 2*sqrt (m:ℝ)/sqrt 2 = sqrt 2*sqrt (m:ℝ) := by
    apply (div_eq_iff hS.ne').2
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    linear_combination -sqrt (m:ℝ) * hsq
  rw [hrew] at hb
  linarith only [hsum.trans (hb.trans hprod)]

theorem fitted_mass_sum_global {n : ℕ} (hn : 0<n) :
    (∑ k ∈ Finset.range (n+1), fittedMass n k) ≤ 4*sqrt (n:ℝ) := by
  let m := n/2
  have hm : 2*m≤n := by dsimp [m]; omega
  have he : m+1+(n-m)=n+1 := by dsimp [m]; omega
  rw [←he, Finset.sum_range_add]
  have hr : (∑ k ∈ Finset.range (n-m), fittedMass n (m+1+k)) =
      ∑ k ∈ Finset.range (n-m), fittedMass n k := by
    rw [←Finset.sum_range_reflect (fun k => fittedMass n (m+1+k)) (n-m)]
    apply Finset.sum_congr rfl
    intro k hk
    have hkr := Finset.mem_range.mp hk
    have hEq : m+1+(n-m-1-k)=n-k := by omega
    rw [hEq, fitted_reflect (by omega : k≤n)]
  rw [hr]
  have ha := sum_fitted_half hn hm
  have hb : (∑ k ∈ Finset.range (n-m), fittedMass n k) ≤
      ∑ k ∈ Finset.range (m+1), fittedMass n k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.range_mono
      dsimp [m]; omega
    · intro k _ _
      unfold fittedMass
      positivity
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hroot : 1≤sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt hn1
  linarith only [ha,hb,hroot]

theorem small_tilt_all_orders {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) (hTilt : a ≤ 1/(16*(n:ℝ))) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 :=
  small_tilt_of_mass_bound hn hp hp' ha hTilt (fitted_mass_sum_global hn)

#print axioms small_tilt_all_orders
end SharpKL
