import SharpKLInwardOrderCentral
import SharpKLInwardOrderHigh
import SharpKLInwardSmallTilt

namespace SharpKL
open Real Set

/-- For sample sizes at least 1024 the inward cap holds at every tilt
    throughout the nonsparse probability quarter. -/
theorem inward_order_near_half {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : p∈Icc (1/4) (1/2)) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hnr : (1024:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0<n := by omega
  have hp₀ : 0<p := by linarith only [hp.1]
  have hp₁ : p<1 := by linarith only [hp.2]
  by_cases hT : a*(n:ℝ)≤9/25
  · exact signed_large_n_small_sample_tilt hn hp₀ hp₁ ha.1 hT
  by_cases hU : a*(n:ℝ)≤320
  · exact inward_order_compact_highP hn₀ ha.1 hnr hp ⟨by linarith only [hT],hU⟩
  have hq : (256:ℝ)≤(n:ℝ)*p := by
    have h := mul_le_mul hnr hp.1 (by norm_num : (0:ℝ)≤1/4) (Nat.cast_nonneg n)
    norm_num at h
    exact h
  exact inward_order_high_sample_tilt hn₀ hp₀ hp.2 ha.1 ha.2 hn hq (by linarith only [hU])

#print axioms inward_order_near_half
end SharpKL
