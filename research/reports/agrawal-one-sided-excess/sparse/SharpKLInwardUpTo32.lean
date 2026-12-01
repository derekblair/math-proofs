import SharpKLTinyInward
import SharpKLEquality
import SharpKLResidualUpTo32

namespace SharpKL
open Real

/-- Complete inward sign through order 32, with no cutoff in probability or
positive tilt. The generic ultra-sparse and low-tilt lemmas close the edges of
the certified rectangle. -/
theorem derivative_inward_up_to_32 {n : ℕ} (hn : 0<n) (h32 : n≤32) {p a : ℝ}
    (hp : 0<p) (hpU : p≤1/2) (ha : 0≤a) (haU : a≤1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  have hP : p<1 := by linarith only [hpU]
  by_cases h1 : n=1
  · subst n
    exact one_trial_sharp hp hP haU
  by_cases hT : a≤1/(16*(n:ℝ))
  · exact small_tilt_all_orders hn hp hP ha hT
  by_cases hB : (1:ℝ)/2^60 ≤ p
  · exact inward_rectangles_up_to_32 (by omega) h32 hB hpU (le_of_not_ge hT) haU
  apply derivative_tiny_intensity_inward hn hp hP ha
  rw [exp_neg,←one_div]
  apply (le_div_iff₀ (exp_pos (34:ℝ))).2
  have hE : exp (34:ℝ) ≤ 2^55 := by
    rw [show (34:ℝ) = (34:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 34).trans (by norm_num)
  have hN : (n:ℝ)≤32 := by exact_mod_cast h32
  have hQ : (n:ℝ)*p ≤ (1:ℝ)/2^55 := by
    have h := mul_le_mul hN (le_of_not_ge hB) hp.le (by norm_num : (0:ℝ)≤32)
    exact h.trans (by norm_num)
  exact (mul_le_mul hQ hE (exp_pos _).le (by positivity)).trans (by norm_num)

#print axioms derivative_inward_up_to_32
end SharpKL
