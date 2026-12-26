import SharpKLInwardSmallTilt

namespace SharpKL
open Real Set

/-- A weak log-2 bound suffices for a useful uniform linear KL
lower envelope in the ultra-small probability regime. -/
theorem inward_tinyP_linear_KL {p r : ℝ} (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ))
    (hr : r∈Icc (sqrt p) 1) :
    23*r≤unitKL p r := by
  have hpU : p≤1 := hp'.trans (by norm_num)
  have hr0 : 0<r := (sqrt_pos.2 hp).trans_le hr.1
  have hlog₂ : (1/2:ℝ)≤log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith only [h]
  have hpLog := log_le_log hp hp'
  rw [Real.log_zpow] at hpLog
  push_cast at hpLog
  have hLogP : log p≤ -48 := by linarith only [hpLog,hlog₂]
  have hS : log (sqrt p)=log p/2 := by
    have he := Real.log_mul (sqrt_pos.2 hp).ne' (sqrt_pos.2 hp).ne'
    rw [←pow_two,sq_sqrt hp.le] at he
    linarith only [he]
  have hrLog := log_le_log (sqrt_pos.2 hp) hr.1
  rw [hS] at hrLog
  have hRL : 24≤log r-log p := by linarith only [hLogP,hrLog]
  have hRest : -r≤(1-r)*log (1-r) := by
    rcases hr.2.eq_or_lt with h|h
    · rw [h]
      simp
    · have hR := sub_pos.mpr h
      have hh := log_le_sub_one_of_pos (inv_pos.mpr hR)
      rw [log_inv] at hh
      have ht := mul_le_mul_of_nonneg_left hh hR.le
      have he : (1-r)*((1-r)⁻¹-1)=r := by field_simp [hR.ne']; ring
      rw [he] at ht
      linarith only [ht]
  have hP : 0≤(1-r)*(-log (1-p)) :=
    mul_nonneg (sub_nonneg.mpr hr.2) (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hpU)
      (by linarith only [hp])))
  have hMain := mul_le_mul_of_nonneg_left hRL hr0.le
  unfold unitKL
  nlinarith only [hMain,hRest,hP]

theorem kernel_upper_exp_half (z : ℝ) :
    kernel z≤(2*exp (-1))*exp (-z/2) := by
  have he : kernel z = 2*(kernel (z/2)*exp (-z/2)) := by
    unfold kernel
    rw [show -z= -z/2+ -z/2 by ring,exp_add]
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_right (kernel_peak (z/2)) (exp_pos (-z/2)).le
  nlinarith only [h]

theorem inward_tinyP_gate_linear {p r : ℝ} (hp : 0<p)
    (hp' : p≤(2:ℝ)^(-96:ℤ)) (hr : r∈Icc (sqrt p) 1) :
    23*r≤unitUpperKL p r := by
  have hpU : p≤1 := hp'.trans (by norm_num)
  have hSq : p≤sqrt p := by
    have h := sqrt_le_sqrt (show p^2≤p by
      nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hpU)])
    rwa [sqrt_sq hp.le] at h
  unfold unitUpperKL
  rw [max_eq_right (hSq.trans hr.1)]
  exact inward_tinyP_linear_KL hp hp' hr

#print axioms inward_tinyP_gate_linear
#print axioms kernel_upper_exp_half
end SharpKL

