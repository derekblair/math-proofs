import SharpKLOutwardClipScalars
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SharpKL
open Real

theorem weighted_kernel_anti {x y : ℝ} (hx : 3/2≤x) (hxy : x≤y) :
    sqrt y*kernel y≤sqrt x*kernel x := by
  have hEq (z : ℝ) (hz : 0≤z) :
      (sqrt z*kernel z)^2 = ((3/2:ℝ)*kernel ((2/3:ℝ)*z))^3 := by
    unfold kernel
    simp only [mul_pow,sq_sqrt hz]
    have hE : exp (-z)^2=exp (-(2/3*z))^3 := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hE]
    ring
  have hx0 : 0≤x := by linarith only [hx]
  have hy0 : 0≤y := hx0.trans hxy
  have hs := kernel_anti (show (1:ℝ)≤(2/3)*x by linarith only [hx])
    (show (1:ℝ)≤(2/3)*y by linarith only [hx,hxy])
    (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ)≤2/3))
  have hs' := mul_le_mul_of_nonneg_left hs (show (0:ℝ)≤3/2 by norm_num)
  have hL : 0≤(3/2:ℝ)*kernel ((2/3:ℝ)*y) := by unfold kernel; positivity
  have hR : 0≤sqrt x*kernel x := by unfold kernel; positivity
  have hh := pow_le_pow_left₀ hL hs' 3
  rw [←hEq y hy0,←hEq x hx0] at hh
  apply nonneg_le_nonneg_of_sq_le_sq hR
  simpa only [pow_two] using hh

private theorem exp_39_5_gt_2300 : (2300:ℝ)<exp (39/5) := by
  have hE : (2718/1000:ℝ)<exp 1 := by linarith only [exp_one_gt_d9]
  have hP : (2718/1000:ℝ)^7≤(exp 1)^7 :=
    pow_le_pow_left₀ (by norm_num) hE.le _
  have hQ := quadratic_le_exp_of_nonneg (show (0:ℝ)≤4/5 by norm_num)
  have hEq : exp (39/5:ℝ)=(exp 1)^7*exp (4/5) := by
    rw [show (39/5:ℝ)=(7:ℕ)*(1:ℝ)+4/5 by norm_num,exp_add,exp_nat_mul]
  rw [hEq]
  calc
    _ < (2718/1000:ℝ)^7*(1+4/5+(4/5)^2/2) := by norm_num
    _ ≤ _ := mul_le_mul hP hQ (by norm_num) (by positivity)

theorem far_weighted_kernel_budget {τ : ℝ} (hτ : 60≤τ) :
    2*sqrt τ*(1/22+29/25)*kernel ((13/100)*τ) ≤ 67/1000 := by
  let c : ℝ := 13/100
  have hc : 0<c := by norm_num [c]
  have hτ0 : 0≤τ := by linarith only [hτ]
  have hMono := weighted_kernel_anti (show (3/2:ℝ)≤c*60 by norm_num [c])
    (mul_le_mul_of_nonneg_left hτ hc.le)
  have hCmp : sqrt τ*kernel (c*τ)≤sqrt (60:ℝ)*kernel (c*60) := by
    rw [sqrt_mul hc.le,sqrt_mul hc.le] at hMono
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hc)
    simpa only [mul_assoc] using hMono
  have h60 : sqrt (60:ℝ)≤8 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←pow_two (sqrt _),sq_sqrt (by norm_num : (0:ℝ)≤60)]
    norm_num
  have hF : kernel (c*60)≤(39/5:ℝ)/2300 := by
    unfold c kernel
    rw [show (13/100:ℝ)*60=39/5 by norm_num,exp_neg]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2300) exp_39_5_gt_2300.le)
      (by norm_num)
  have hF0 : 0≤kernel (c*60) := by unfold c kernel; positivity
  have hr : sqrt τ*kernel (c*τ)≤8*((39/5:ℝ)/2300) :=
    hCmp.trans (mul_le_mul h60 hF hF0 (by norm_num))
  have hh := mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤2*(1/22+29/25) by norm_num)
  dsimp [c] at hh
  linarith only [hh]

#print axioms weighted_kernel_anti
#print axioms far_weighted_kernel_budget
end SharpKL
