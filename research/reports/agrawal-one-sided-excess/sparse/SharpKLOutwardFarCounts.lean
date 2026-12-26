import SharpKLOutwardFarScalar
import SharpKLTinyTail

namespace SharpKL
open Real Set
open scoped BigOperators

theorem fitted_mass_prefix_pi {n m : ℕ} (hn : 0<n) (hm : 2*m≤n) :
    (∑ j ∈ Finset.range (m+1), fittedMass n j)≤1+2*sqrt (m:ℝ)/sqrt π := by
  rw [Finset.sum_range_succ']
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have h0 : fittedMass n 0=1 := by simp [fittedMass,hnR.ne']
  rw [h0]
  have hs : (∑ j ∈ Finset.range m, fittedMass n (j+1))≤
      (∑ j ∈ Finset.range m, (1:ℝ)/sqrt (((j+1):ℕ):ℝ))/sqrt π := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [div_div,mul_comm (sqrt (((j+1):ℕ):ℝ))]
    exact fitted_mass_half_pi (by omega) (by omega)
  have hB := div_le_div_of_nonneg_right (sum_inv_sqrt_le m) (sqrt_nonneg π)
  linarith only [hs.trans hB]

noncomputable def outwardFarMass (n : ℕ) (p a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (⌊(n:ℝ)*p⌋₊+1),
    if (j:ℝ)/(n:ℝ)≤clipProb p 1 then
      fittedMass n j*kernel ((a*(n:ℝ))*unitLowerKL p ((j:ℝ)/(n:ℝ))) else 0

/-- The actual far failure counts, including the zero-failure endpoint,
have normalized contribution at most 67/1000 in the high-tilt regime. -/
theorem outward_far_counts_bound {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a)
    (hB : 512≤(n:ℝ)*p) (hT : 60≤a*((n:ℝ)*p)) :
    2*sqrt a*outwardFarMass n p a≤67/1000 := by
  let B := (n:ℝ)*p
  let m := ⌊B⌋₊
  let τ := a*B
  let σ := a*(n:ℝ)
  let z := ((13/100):ℝ)*τ
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hp1 : p<1 := by linarith only [hp']
  have hBp : 0<B := by dsimp [B]; positivity
  have hB' : (512:ℝ)≤B := hB
  have hm : (m:ℝ)≤B := Nat.floor_le hBp.le
  have hHalf : 2*m≤n := by
    have hD := mul_le_mul_of_nonneg_left hp' hnR.le
    have hR : (2:ℝ)*(m:ℝ)≤(n:ℝ) := by
      dsimp [B] at hm
      linarith only [hm,hD]
    exact_mod_cast hR
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hz : 1≤z := by
    have hh : (60:ℝ)≤τ := hT
    dsimp [z]
    linarith only [hh]
  have hzK : 0≤kernel z := by unfold kernel; positivity
  have hClip : clipProb p 1≤p := clipProb_le_mean hp hp1 (by norm_num)
  have hP (j : ℕ) (hj : j≤m) :
      (j:ℝ)/(n:ℝ)≤p := by
    apply (div_le_iff₀ hnR).2
    have hh : (j:ℝ)≤m := by exact_mod_cast hj
    simpa [B,mul_comm] using hh.trans hm
  have hS : outwardFarMass n p a≤
      (∑ j ∈ Finset.range (m+1), fittedMass n j)*kernel z := by
    unfold outwardFarMass
    change (∑ j ∈ Finset.range (m+1), _) ≤ _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hf : 0≤fittedMass n j := by unfold fittedMass; positivity
    split
    · rename_i hfar
      have hjm : j≤m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hJ := hP j hjm
      have hk := unitKL_antitone hp hp1 ⟨by positivity,hJ⟩
        ⟨(clipProb_pos hp hp1 1).le,hClip⟩ hfar
      change clipKL p 1≤unitKL p ((j:ℝ)/(n:ℝ)) at hk
      have hK := (clipKL_one_lower hp hp').le.trans hk
      have hZ : z≤σ*unitLowerKL p ((j:ℝ)/(n:ℝ)) := by
        unfold unitLowerKL
        rw [min_eq_right hJ]
        have hh := mul_le_mul_of_nonneg_left hK hσ
        dsimp [z,τ,σ,B]
        nlinarith only [hh]
      exact mul_le_mul_of_nonneg_left (kernel_anti hz (hz.trans hZ) hZ) hf
    · exact mul_nonneg hf hzK
  have hM : (∑ j ∈ Finset.range (m+1), fittedMass n j) ≤1+2*sqrt B/sqrt π := by
    apply (fitted_mass_prefix_pi hn hHalf).trans
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm) (by norm_num : 0≤(2:ℝ))) (sqrt_nonneg π)
    linarith only [h]
  have hA : sqrt a≤sqrt τ/22 := by
    apply (le_div_iff₀ (by norm_num : 0<(22:ℝ))).2
    apply nonneg_le_nonneg_of_sq_le_sq (sqrt_nonneg _)
    have hτ0 : 0≤τ := by dsimp [τ]; positivity
    simp only [←pow_two,mul_pow,sq_sqrt hτ0,sq_sqrt ha]
    have h := mul_le_mul_of_nonneg_left hB' ha
    change a*512≤τ at h
    linarith only [h,ha]
  have hPi : (2:ℝ)/sqrt π≤29/25 := by
    apply (div_le_iff₀ (sqrt_pos.mpr pi_pos)).2
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [←pow_two,←pow_two,mul_pow,sq_sqrt pi_pos.le]
    nlinarith only [Real.pi_gt_three]
  have hId : sqrt a * (2*sqrt B/sqrt π) = sqrt τ * (2/sqrt π) := by
    have h := Real.sqrt_mul ha B
    change sqrt τ=sqrt a*sqrt B at h
    rw [h]
    ring
  have hF : 2*sqrt a*(1+2*sqrt B/sqrt π)≤2*sqrt τ*(1/22+29/25) := by
    have h := mul_le_mul_of_nonneg_left hPi (sqrt_nonneg τ)
    nlinarith only [hA,h,hId]
  calc
    _ ≤ 2*sqrt a*((1+2*sqrt B/sqrt π)*kernel z) :=
      mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_right hM hzK)) (by positivity)
    _ = (2*sqrt a*(1+2*sqrt B/sqrt π))*kernel z := by ring
    _ ≤ (2*sqrt τ*(1/22+29/25))*kernel z := mul_le_mul_of_nonneg_right hF hzK
    _ ≤ _ := far_weighted_kernel_budget hT

#print axioms fitted_mass_prefix_pi
#print axioms outward_far_counts_bound
end SharpKL
