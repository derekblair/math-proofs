import SharpKLInwardFinite33to64All

namespace SharpKL
open Real Set

theorem inward_finite_tiny_threshold : (2:ℝ)^(-50:ℤ)≤exp (-34) := by
  have hE : exp (1:ℝ)≤272/100 := by linarith only [exp_one_lt_d9]
  have hp := pow_le_pow_left₀ (exp_pos (1:ℝ)).le hE 34
  have hh : exp (34:ℝ)≤(2:ℝ)^50 := by
    rw [show (34:ℝ)=(34:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact hp.trans (by norm_num)
  have hZ : (2:ℝ)^(-50:ℤ)=((2:ℝ)^50)⁻¹ := by norm_num
  rw [hZ,exp_neg]
  exact inv_anti₀ (exp_pos _) hh

theorem inward_complete_33to64 {n : ℕ} (hn : n∈Icc (33:ℕ) 64) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hn₀ : 0<n := by have hh := hn.1; omega
  have hp₁ : p<1 := by linarith only [hp']
  by_cases h : (2:ℝ)^(-50:ℤ)≤(n:ℝ)*p
  · apply inward_33to64_sharp hn hp hp' ha ⟨h,?_⟩
    have hN : (n:ℝ)≤64 := by exact_mod_cast hn.2
    have hh := mul_le_mul hp' hN (Nat.cast_nonneg (α:=ℝ) n) (by norm_num : (0:ℝ)≤1/2)
    norm_num at hh ⊢
    simpa only [mul_comm p] using hh
  · exact derivative_tiny_intensity_inward hn₀ hp hp₁ ha.1 ((le_of_not_ge h).trans inward_finite_tiny_threshold)

#print axioms inward_complete_33to64
end SharpKL
