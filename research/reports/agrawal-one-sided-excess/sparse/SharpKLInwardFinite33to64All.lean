import SharpKLInwardFinite33to64Join4

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem inward_33to64_sharp {n : ℕ} (hn : n∈Icc (33:ℕ) 64) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1)
    (hq : (n:ℝ)*p∈Icc ((2:ℝ)^(-50:ℤ)) (576460752303423488/(2:ℝ)^54)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  apply @InwardFinite33to64Cert0 n p a hn hp hp' _ _
  · convert hq using 1 <;> norm_num
  · convert ha using 1 <;> norm_num [tiltScale17]

#print axioms inward_33to64_sharp
end SharpKL
