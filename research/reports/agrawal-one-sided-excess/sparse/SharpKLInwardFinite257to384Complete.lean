import SharpKLInwardFinite33to64Complete
import SharpKLInwardFinite257to384All
namespace SharpKL
open Real Set

theorem inward_complete_257to384 {n : ℕ} (hn : n∈Icc (257:ℕ) 384) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hn₀ : 0<n := by have hh := hn.1; omega
  have hp₁ : p<1 := by linarith only [hp']
  by_cases h : (2:ℝ)^(-50:ℤ)≤(n:ℝ)*p
  · apply inward_257to384_sharp hn hp hp' ha ⟨h,?_⟩
    have hN : (n:ℝ)≤384 := by exact_mod_cast hn.2
    have hh := mul_le_mul hp' hN (Nat.cast_nonneg (α:=ℝ) n) (by norm_num : (0:ℝ)≤1/2)
    norm_num at hh ⊢
    simpa only [mul_comm p] using hh
  · exact derivative_tiny_intensity_inward hn₀ hp hp₁ ha.1 ((le_of_not_ge h).trans inward_finite_tiny_threshold)

#print axioms inward_complete_257to384
end SharpKL
