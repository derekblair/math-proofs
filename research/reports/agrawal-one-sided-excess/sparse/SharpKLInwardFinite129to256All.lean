import SharpKLInwardFinite129to256Join8

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem inward_129to256_sharp {n : ℕ} (hn : n∈Icc (129:ℕ) 256) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1)
    (hq : (n:ℝ)*p∈Icc ((2:ℝ)^(-50:ℤ)) (2305843009213693952/(2:ℝ)^54)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  apply @InwardFinite129to256Cert0 n p a hn hp hp' _ _
  · convert hq using 1 <;> norm_num
  · convert ha using 1 <;> norm_num [tiltScale17]

#print axioms inward_129to256_sharp
end SharpKL
