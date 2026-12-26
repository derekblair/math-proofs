import SharpKLInwardSparseScore

namespace SharpKL
open Real Set
open scoped BigOperators

private theorem exp_twelve_gt_160000 : (160000:ℝ)<exp 12 := by
  rw [show (12:ℝ)=(12:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2718/1000)
    (show (2718/1000:ℝ)≤exp 1 by linarith only [Real.exp_one_gt_d9]) 12
  exact (by norm_num : (160000:ℝ)<(2718/1000)^12).trans_le h

theorem inward_sparse_far_scalar {σ : ℝ} (hσ : 64≤σ) :
    2*sqrt σ*(133/80)*kernel ((3/16)*σ) ≤ 2/1000 := by
  let c : ℝ := 3/16
  have hc : 0<c := by norm_num [c]
  have hZ := weighted_kernel_anti (show (3/2:ℝ)≤c*64 by norm_num [c])
    (mul_le_mul_of_nonneg_left hσ hc.le)
  have hCmp : sqrt σ*kernel (c*σ)≤sqrt (64:ℝ)*kernel (c*64) := by
    rw [sqrt_mul hc.le,sqrt_mul hc.le] at hZ
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hc)
    simpa only [mul_assoc] using hZ
  have hR : sqrt (64:ℝ)≤8 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←pow_two (sqrt _),sq_sqrt (by norm_num : (0:ℝ)≤64)]
    norm_num
  have hK : kernel (c*64)≤(12:ℝ)/160000 := by
    unfold c kernel
    rw [show (3/16:ℝ)*64=12 by norm_num,exp_neg]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<160000) exp_twelve_gt_160000.le)
      (by norm_num)
  have hK0 : 0≤kernel (c*64) := by unfold c kernel; positivity
  have hM := hCmp.trans (mul_le_mul hR hK hK0 (show (0:ℝ)≤8 by norm_num))
  have hT := mul_le_mul_of_nonneg_left hM (show 0≤(2:ℝ)*(133/80) by norm_num)
  dsimp [c] at hT
  linarith only [hT]


theorem inward_small_intensity_far {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a)
    (hq : (n:ℝ)*p≤1/192) (hσ : 64≤a*(n:ℝ)) :
    2*sqrt a*(∑ j ∈ Finset.range (n-n/32),
      fittedMass n (n/32+1+j)*gatedKernel n (n/32+1+j) p a) ≤ 2/1000 := by
  let m := n/32
  let σ := a*(n:ℝ)
  let z := (3/16:ℝ)*σ
  have h0 : 0<n := by omega
  have hNR : (0:ℝ)<n := by exact_mod_cast h0
  have hz1 : 1≤z := by dsimp [z,σ]; linarith only [hσ]
  have hz0 : 0≤kernel z := by unfold kernel; positivity
  have hM (k : ℕ) : 0≤fittedMass n k := by unfold fittedMass; positivity
  have hLen : m+1+(n-m)=n+1 := by dsimp [m]; omega
  have hMs : (∑ j ∈ Finset.range (n-m), fittedMass n (m+1+j))≤
      ∑ j ∈ Finset.range (n+1), fittedMass n j := by
    rw [←hLen,Finset.sum_range_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hM j)
  have hT : (∑ j ∈ Finset.range (n-m),
      fittedMass n (m+1+j)*gatedKernel n (m+1+j) p a)≤
      (∑ j ∈ Finset.range (n-m), fittedMass n (m+1+j))*kernel z := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    let k := m+1+j
    have hJ := Finset.mem_range.mp hj
    have hk : 0<k := by dsimp [k]; omega
    have hkn : k≤n := by dsimp [k]; omega
    have hcut : n<32*k := by dsimp [k,m]; omega
    have hcutR : (n:ℝ)≤32*(k:ℝ) := by exact_mod_cast hcut.le
    apply mul_le_mul_of_nonneg_left _ (hM k)
    change gatedKernel n k p a≤kernel z
    unfold gatedKernel
    split
    · have hs := inward_small_intensity_score_far h0 hk hkn hp hp' hq hn hcut
      have hz : z≤a*binScore n k p := by
        dsimp [z,σ]
        nlinarith only [mul_le_mul_of_nonneg_left hs ha,
          mul_le_mul_of_nonneg_left hcutR ha]
      exact kernel_anti hz1 (hz1.trans hz) hz
    · exact hz0
  change 2*sqrt a*(∑ j ∈ Finset.range (n-m),
      fittedMass n (m+1+j)*gatedKernel n (m+1+j) p a)≤_
  calc
    _ ≤ (2*sqrt a)*((∑ j ∈ Finset.range (n-m),fittedMass n (m+1+j))*kernel z) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ (2*sqrt a)*(((133/80:ℝ)*sqrt (n:ℝ))*kernel z) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hMs.trans (fitted_mass_sum_large_n hn)) hz0) (by positivity)
    _ = 2*sqrt σ*(133/80)*kernel z := by
      rw [show sqrt σ=sqrt a*sqrt (n:ℝ) from sqrt_mul ha _]
      ring
    _ ≤ _ := inward_sparse_far_scalar hσ

#print axioms inward_small_intensity_far
end SharpKL
