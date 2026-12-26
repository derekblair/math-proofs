import SharpKLInwardOrderTree11

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000


theorem inward_order_compact_lowP {n : ℕ} (hn : 0<n) {p a : ℝ} (ha : 0≤a)
    (hN : 1024≤(n:ℝ)) (hp : p∈Icc ((2:ℝ)^(-96:ℤ)) (1/4))
    (hσ : a*(n:ℝ)∈Icc (1/4) 64) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  apply @orderNode0 n p a hn ha hN
  · convert hp using 1 <;> norm_num
  · convert hσ using 1 <;> norm_num

#print axioms inward_order_compact_lowP

theorem inward_order_compact_highP {n : ℕ} (hn : 0<n) {p a : ℝ} (ha : 0≤a)
    (hN : 1024≤(n:ℝ)) (hp : p∈Icc (1/4) (1/2))
    (hσ : a*(n:ℝ)∈Icc (1/4) 320) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  apply @orderNode373 n p a hn ha hN
  · convert hp using 1 <;> norm_num
  · convert hσ using 1 <;> norm_num

#print axioms inward_order_compact_highP

end SharpKL
