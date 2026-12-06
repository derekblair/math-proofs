import SharpKLOutwardMidCapsAll
import SharpKLOutwardMass256All
import SharpKLOutwardThrough32

namespace SharpKL
open Real Set

/-- The outward binomial KL derivative cap holds at every sample size,
failure probability, and tilt, including the endpoint by degeneracy. -/
theorem outward_sharp_all {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : p∈Icc (0:ℝ) (1/2)) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a)≤2/exp 1 := by
  rcases hp.1.eq_or_lt with h|hp₀
  · rw [←h,sub_zero,signedMoment_one_deriv,mul_zero]
    positivity
  by_cases hq : (n:ℝ)*p≤32
  · exact outward_through_32_sharp hn hp₀ hp.2 ha hq
  by_cases hq' : 256≤(n:ℝ)*p
  · exact outward_m256_sharp hn hp₀ hp.2 ha hq'
  by_cases hT : 64≤a*((n:ℝ)*p)
  · exact outward_right_high_tau_sharp hn hp₀ hp.2 ha hT
  · exact outward_mid_q32to256_sharp hn hp₀ hp.2 ha
      ⟨le_of_not_ge hq,le_of_not_ge hq'⟩ (le_of_not_ge hT)

#print axioms outward_sharp_all
end SharpKL
