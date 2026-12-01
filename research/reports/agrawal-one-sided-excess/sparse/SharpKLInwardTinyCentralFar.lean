import SharpKLInwardMidpointFar
import SharpKLInwardTinyPScalar

namespace SharpKL
open Real Set
open scoped BigOperators

private theorem exp_207_50_gt_60 : (60:ℝ)<exp (207/50) := by
  have hE : (2718/1000:ℝ)<exp 1 := by linarith only [exp_one_gt_d9]
  have hP : (2718/1000:ℝ)^4≤(exp 1)^4 :=
    pow_le_pow_left₀ (by norm_num) hE.le _
  have hQ := quadratic_le_exp_of_nonneg (show (0:ℝ)≤7/50 by norm_num)
  have hEq : exp (207/50:ℝ)=(exp 1)^4*exp (7/50) := by
    rw [show (207/50:ℝ)=(4:ℕ)*(1:ℝ)+7/50 by norm_num,exp_add,exp_nat_mul]
  rw [hEq]
  calc
    _ < (2718/1000:ℝ)^4*(1+7/50+(7/50)^2/2) := by norm_num
    _ ≤ _ := mul_le_mul hP hQ (by norm_num) (by positivity)

theorem inward_tiny_central_far_scalar {σ : ℝ} (hσ : 9/25≤σ) :
    2*sqrt σ*(133/80)*kernel ((23/2)*σ) ≤ 14/100 := by
  let c : ℝ := 23/2
  have hc : 0<c := by norm_num [c]
  have hZ := weighted_kernel_anti (show (3/2:ℝ)≤c*(9/25) by norm_num [c])
    (mul_le_mul_of_nonneg_left hσ hc.le)
  have hCmp : sqrt σ*kernel (c*σ)≤sqrt (9/25:ℝ)*kernel (c*(9/25)) := by
    rw [sqrt_mul hc.le,sqrt_mul hc.le] at hZ
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hc)
    simpa only [mul_assoc] using hZ
  have hR : sqrt (9/25:ℝ)≤3/5 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←pow_two (sqrt _),sq_sqrt (by norm_num : (0:ℝ)≤9/25)]
    norm_num
  have hK : kernel (c*(9/25))≤(207/50:ℝ)/60 := by
    unfold c kernel
    rw [show (23/2:ℝ)*(9/25)=207/50 by norm_num,exp_neg]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<60) exp_207_50_gt_60.le)
      (by norm_num)
  have hK0 : 0≤kernel (c*(9/25)) := by unfold c kernel; positivity
  have hM := hCmp.trans (mul_le_mul hR hK hK0 (show (0:ℝ)≤3/5 by norm_num))
  have hT := mul_le_mul_of_nonneg_left hM (show 0≤(2:ℝ)*(133/80) by norm_num)
  dsimp [c] at hT
  linarith only [hT]

/-- Actual binomial tail contribution after any clip endpoint whose
per-trial rate is at least 23/2. This includes the endpoint atom. -/
theorem inward_tiny_central_far_counts {n : ℕ} (hN : 1024≤n) {p a c : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) (hc : c∈Icc (0:ℝ) 1)
    (hσ : 9/25≤a*(n:ℝ)) (hK : (23/2:ℝ)≤unitUpperKL p c) :
    2*sqrt a*inwardFarMass n p a c≤14/100 := by
  let σ := a*(n:ℝ)
  let z := (23/2:ℝ)*σ
  have hn : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hσ0 : 0≤σ := by unfold σ; positivity
  have hz1 : 1≤z := by unfold z σ; linarith only [hσ]
  have hz0 : 0≤kernel z := by unfold kernel; exact mul_nonneg (by linarith only [hz1]) (exp_pos _).le
  have hm (j : ℕ) : 0≤fittedMass n j := by unfold fittedMass; positivity
  have hSum : inwardFarMass n p a c≤(∑ j ∈ Finset.range (n+1),fittedMass n j)*kernel z := by
    unfold inwardFarMass
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hk : j≤n := by have h := Finset.mem_range.mp hj; omega
    split
    · rename_i h
      rw [gatedKernel_to_continuum hn hk]
      apply mul_le_mul_of_nonneg_left _ (hm j)
      have hR : (j:ℝ)/(n:ℝ)∈Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hnR).2 (by exact_mod_cast hk)⟩
      have hCmp := mul_le_mul_of_nonneg_left
        (hK.trans ((unitUpperKL_mono hp hp') hc hR h)) hσ0
      have hCmp' : z≤σ*unitUpperKL p ((j:ℝ)/(n:ℝ)) := by
        unfold z
        simpa only [mul_comm (23/2:ℝ) σ] using hCmp
      exact kernel_anti hz1 (hz1.trans hCmp') hCmp'
    · exact mul_nonneg (hm j) hz0
  have hA : 0≤2*sqrt a := by positivity
  calc
    _ ≤ (2*sqrt a)*((∑ j ∈ Finset.range (n+1),fittedMass n j)*kernel z) :=
      mul_le_mul_of_nonneg_left hSum hA
    _ ≤ (2*sqrt a)*(((133/80:ℝ)*sqrt (n:ℝ))*kernel z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fitted_mass_sum_large_n hN) hz0) hA
    _ = 2*sqrt σ*(133/80)*kernel z := by
      rw [show sqrt σ=sqrt a*sqrt (n:ℝ) from sqrt_mul ha _]
      ring
    _ ≤ _ := inward_tiny_central_far_scalar hσ



#print axioms inward_tiny_central_far_counts
end SharpKL
