import SharpKLOutwardHighIntensity

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

private theorem exp_208_25_gt_4000 : (4000:ℝ)<exp (208/25) := by
  have hE : (2718/1000:ℝ)<exp 1 := by linarith only [exp_one_gt_d9]
  have hP : (2718/1000:ℝ)^8≤(exp 1)^8 :=
    pow_le_pow_left₀ (by norm_num) hE.le _
  have hQ := quadratic_le_exp_of_nonneg (show (0:ℝ)≤8/25 by norm_num)
  have hEq : exp (208/25:ℝ)=(exp 1)^8*exp (8/25) := by
    rw [show (208/25:ℝ)=(8:ℕ)*(1:ℝ)+8/25 by norm_num,exp_add,exp_nat_mul]
  rw [hEq]
  calc
    _ < (2718/1000:ℝ)^8*(1+8/25+(8/25)^2/2) := by norm_num
    _ ≤ _ := mul_le_mul hP hQ (by norm_num) (by positivity)

theorem outward_right_far_budget {τ : ℝ} (hτ : 64≤τ) :
    2*sqrt τ*(1/8+29/25)*kernel ((13/100)*τ) ≤ 43/1000 := by
  let c : ℝ := 13/100
  have hc : 0<c := by norm_num [c]
  have hτ0 : 0≤τ := by linarith only [hτ]
  have hMono := weighted_kernel_anti (show (3/2:ℝ)≤c*64 by norm_num [c])
    (mul_le_mul_of_nonneg_left hτ hc.le)
  have hCmp : sqrt τ*kernel (c*τ)≤sqrt (64:ℝ)*kernel (c*64) := by
    rw [sqrt_mul hc.le,sqrt_mul hc.le] at hMono
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hc)
    simpa only [mul_assoc] using hMono
  have h64 : sqrt (64:ℝ)≤8 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←pow_two (sqrt _),sq_sqrt (by norm_num : (0:ℝ)≤64)]
    norm_num
  have hF : kernel (c*64)≤(208/25:ℝ)/4000 := by
    unfold c kernel
    rw [show (13/100:ℝ)*64=208/25 by norm_num,exp_neg]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<4000) exp_208_25_gt_4000.le)
      (by norm_num)
  have hF0 : 0≤kernel (c*64) := by unfold c kernel; positivity
  have hr : sqrt τ*kernel (c*τ)≤8*((208/25:ℝ)/4000) :=
    hCmp.trans (mul_le_mul h64 hF hF0 (by norm_num))
  have hh := mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤2*(1/8+29/25) by norm_num)
  dsimp [c] at hh
  linarith only [hh]

theorem outward_right_far_counts {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a)
    (hB : 64≤(n:ℝ)*p) (hT : 64≤a*((n:ℝ)*p)) :
    2*sqrt a*outwardFarMass n p a≤43/1000 := by
  let B := (n:ℝ)*p
  let m := ⌊B⌋₊
  let τ := a*B
  let σ := a*(n:ℝ)
  let z := ((13/100):ℝ)*τ
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hp1 : p<1 := by linarith only [hp']
  have hBp : 0<B := by dsimp [B]; positivity
  have hB' : (64:ℝ)≤B := hB
  have hm : (m:ℝ)≤B := Nat.floor_le hBp.le
  have hHalf : 2*m≤n := by
    have hD := mul_le_mul_of_nonneg_left hp' hnR.le
    have hR : (2:ℝ)*(m:ℝ)≤(n:ℝ) := by
      dsimp [B] at hm
      linarith only [hm,hD]
    exact_mod_cast hR
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hz : 1≤z := by
    have hh : (64:ℝ)≤τ := hT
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
  have hA : sqrt a≤sqrt τ/8 := by
    apply (le_div_iff₀ (by norm_num : 0<(8:ℝ))).2
    apply nonneg_le_nonneg_of_sq_le_sq (sqrt_nonneg _)
    have hτ0 : 0≤τ := by dsimp [τ]; positivity
    simp only [←pow_two,mul_pow,sq_sqrt hτ0,sq_sqrt ha]
    have h := mul_le_mul_of_nonneg_left hB' ha
    change a*64≤τ at h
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
  have hF : 2*sqrt a*(1+2*sqrt B/sqrt π)≤2*sqrt τ*(1/8+29/25) := by
    have h := mul_le_mul_of_nonneg_left hPi (sqrt_nonneg τ)
    nlinarith only [hA,h,hId]
  calc
    _ ≤ 2*sqrt a*((1+2*sqrt B/sqrt π)*kernel z) :=
      mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_right hM hzK)) (by positivity)
    _ = (2*sqrt a*(1+2*sqrt B/sqrt π))*kernel z := by ring
    _ ≤ (2*sqrt τ*(1/8+29/25))*kernel z := mul_le_mul_of_nonneg_right hF hzK
    _ ≤ _ := outward_right_far_budget hT

theorem outward_right_mesh_budget {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1) (hB : 64≤(n:ℝ)*p) :
    sqrt (2*(a*(n:ℝ))/π) * (1/(n:ℝ)) *
      ((sqrt (clipVar p 1))⁻¹*exp (-1))≤88/1000 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hp1 : p<1 := by linarith only [hp']
  have hV := clipVar_pos hp hp1 1
  have hlo := clipVar_exp_lower hp hp' (t:=1) (by norm_num)
  have hExp : (2718/1000:ℝ)≤exp 1 := by linarith only [exp_one_gt_d9]
  have hPi : (3:ℝ)≤π := pi_gt_three.le
  have hSquare : (sqrt (2*(a*(n:ℝ))/π)*(1/(n:ℝ))*
      ((sqrt (clipVar p 1))⁻¹*exp (-1)))^2 ≤
      (4:ℝ)/(3*(2718/1000)*64) := by
    simp only [mul_pow,div_pow,inv_pow,one_pow,sq_sqrt (by positivity : 0≤2*(a*(n:ℝ))/π),
      sq_sqrt hV.le]
    have hDen : (3:ℝ)*(2718/1000)*64≤π*exp 1*((n:ℝ)*p) := by
      apply mul_le_mul _ hB (by norm_num) (by positivity)
      exact mul_le_mul hPi hExp (by norm_num) pi_pos.le
    have hInv : (clipVar p 1)⁻¹ ≤ 2*exp 1/p := by
      have h := inv_anti₀ (show 0<(p/2)*exp (-1) by positivity) hlo
      apply h.trans_eq
      rw [exp_neg]
      field_simp [hp.ne',(exp_pos (1:ℝ)).ne']
    have heq : (2*(a*(n:ℝ))/π)*(1/(n:ℝ)^2)*
        ((2*exp 1/p)*exp (-1)^2) = 4*a/(π*exp 1*((n:ℝ)*p)) := by
      rw [exp_neg]
      field_simp [hnR.ne',hp.ne',pi_pos.ne',(exp_pos (1:ℝ)).ne']
      ring
    calc
      _ ≤ (2*(a*(n:ℝ))/π)*(1/(n:ℝ)^2)*
        ((2*exp 1/p)*exp (-1)^2) := by
        gcongr
      _ = _ := heq
      _ ≤ 4/(3*(2718/1000)*64) :=
        div_le_div₀ (show (0:ℝ)≤4 by norm_num)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha' (show (0:ℝ)≤4 by norm_num))
          (by norm_num) hDen
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  rw [←pow_two,←pow_two (88/1000:ℝ)]
  exact hSquare.trans (by norm_num)

theorem outward_clip_kernel_budget {p a : ℝ} {n : ℕ} (hp : 0<p) (hp' : p≤1/2)
    (ha : 0≤a) (hT : 64≤a*((n:ℝ)*p)) :
    kernel ((a*(n:ℝ))*clipKL p 1)≤(1/100)*exp (-1) := by
  let z : ℝ := 208/25
  have hK := (clipKL_one_lower hp hp').le
  have hZ : z≤(a*(n:ℝ))*clipKL p 1 := by
    have h := mul_le_mul_of_nonneg_left hK (show 0≤a*(n:ℝ) by positivity)
    dsimp [z]
    nlinarith only [h,hT]
  have hz : (1:ℝ)≤z := by norm_num [z]
  apply (kernel_anti hz (hz.trans hZ) hZ).trans
  have hE : exp (-z)≤1/4000 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) exp_208_25_gt_4000.le
  have hF : (1/3:ℝ)≤exp (-1) := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by positivity) (by linarith only [exp_one_lt_d9])
  unfold kernel
  have h := mul_le_mul_of_nonneg_left hE (show 0≤z by norm_num [z])
  dsimp [z] at h
  linarith only [h,hF]

#print axioms outward_right_mesh_budget
#print axioms outward_right_far_counts
#print axioms outward_clip_kernel_budget
end SharpKL
