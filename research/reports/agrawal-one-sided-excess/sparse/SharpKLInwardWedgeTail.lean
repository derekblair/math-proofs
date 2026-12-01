import SharpKLInwardWedgeRate

namespace SharpKL
open Real Set
open scoped BigOperators
set_option maxRecDepth 10000


private theorem exp_fifteen_half_gt_1750 : (1750:ℝ)<exp (15/2) := by
  have hE : (2718/1000:ℝ)≤exp 1 := by linarith only [exp_one_gt_d9]
  have hP := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2718/1000) hE 7
  have hQ := quadratic_le_exp_of_nonneg (show (0:ℝ)≤1/2 by norm_num)
  rw [show (15/2:ℝ)=(7:ℕ)*(1:ℝ)+1/2 by norm_num,exp_add,exp_nat_mul]
  exact (by norm_num : (1750:ℝ)<(2718/1000)^7*(1+1/2+(1/2)^2/2)).trans_le
    (mul_le_mul hP hQ (by norm_num) (by positivity))

private theorem inward_wedge_geometric (m : ℕ) :
    (∑ j ∈ Finset.range m, exp (-(5/512:ℝ)*((768+j:ℕ):ℝ))) ≤ (104/1750:ℝ) := by
  let r := exp (-(5/512:ℝ))
  have hr : 0<r := exp_pos _
  have hr₁ : r<1 := exp_lt_one_iff.mpr (by norm_num)
  have hR : r≤1/(1+5/512:ℝ) := by
    dsimp [r]
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by simpa only [add_comm] using
      (Real.add_one_le_exp (5/512:ℝ)))
  have hGeom0 : (∑ j ∈ Finset.range m,r^j)≤1/(1-r) := by
    simpa only [Nat.Ico_zero_eq_range,pow_zero] using
      (geom_sum_Ico_le_of_lt_one (m:=0) (n:=m) hr.le hr₁)
  have hGeom : (∑ j ∈ Finset.range m,r^j)≤104 := by
    apply hGeom0.trans
    apply (div_le_iff₀ (sub_pos.mpr hr₁)).2
    linarith only [hR]
  have hF : exp (-(15/2:ℝ))≤1/1750 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) exp_fifteen_half_gt_1750.le
  calc
    _ = exp (-(15/2:ℝ))*(∑ j ∈ Finset.range m,r^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [r]
      rw [←exp_nat_mul,←exp_add]
      congr 1
      push_cast
      ring
    _ ≤ (1/1750:ℝ)*104 := mul_le_mul hF hGeom
      (Finset.sum_nonneg fun _ _ => pow_nonneg hr.le _) (by norm_num)
    _ = _ := by norm_num

theorem inward_wedge_tail {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : a∈Icc (0:ℝ) 1)
    (hq : (n:ℝ)*p∈Icc (1/192) (8/3)) (haq : (3/8)*((n:ℝ)*p)≤a) :
    2*sqrt a*(∑ j ∈ Finset.range (n+1-768),
      fittedMass n (768+j)*gatedKernel n (768+j) p a)≤9/100 := by
  have hN : 0<n := by omega
  have hs : (∑ j ∈ Finset.range (n+1-768),
      fittedMass n (768+j)*gatedKernel n (768+j) p a) ≤
      (2*exp (-1))*(104/1750) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (inward_wedge_geometric (n+1-768)) (by positivity))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    let k := 768+j
    have hj₁ := Finset.mem_range.mp hj
    have hk : k≤n := by dsimp [k]; omega
    have hScore := inward_wedge_tail_score hN (by dsimp [k]; omega : 768≤k) hk hp hp' ha.1 hq haq
    have hG : gatedKernel n k p a≤(2*exp (-1))*exp (-(5/512:ℝ)*(k:ℝ)) := by
      unfold gatedKernel
      split
      · apply (kernel_le_exp_half _).trans
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hScore])) (by positivity)
      · positivity
    change fittedMass n k*gatedKernel n k p a ≤ (2*exp (-1))*exp (-(5/512:ℝ)*(k:ℝ))
    have hh : gatedKernel n k p a*fittedMass n k ≤
        ((2*exp (-1))*exp (-(5/512:ℝ)*(k:ℝ)))*1 :=
      mul_le_mul hG (fitted_mass_le_one hN hk)
        (by unfold fittedMass; positivity) (by positivity)
    simpa only [mul_one,mul_comm (gatedKernel n k p a)] using hh
  have hS : sqrt a≤1 := by simpa only [sqrt_one] using sqrt_le_sqrt ha.2
  have hE : exp (-1:ℝ)≤1000/2718 := by
    rw [exp_neg,show (1000/2718:ℝ)=(2718/1000)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith only [exp_one_gt_d9])
  calc
    _ ≤ (2*sqrt a)*((2*exp (-1))*(104/1750)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (2:ℝ)*((2*exp (-1))*(104/1750)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hS]) (by positivity)
    _ ≤ 9/100 := by linarith only [hE]

#print axioms inward_wedge_tail
end SharpKL
