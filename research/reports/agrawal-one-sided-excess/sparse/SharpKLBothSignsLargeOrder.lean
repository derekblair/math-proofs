import SharpKLBothSignsFromHalf
import SharpKLInwardOrderAll

namespace SharpKL
open Real Set

/-- At sample size 1024 or higher, both signs reach the sharp bound on the full
probability and tilt domains. -/
theorem both_signs_sharp_large_order {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 ∧
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a)≤2/exp 1 :=
  both_signs_sharp_of_inward (by omega) (inward_order_sharp hn) hp ha

#print axioms both_signs_sharp_large_order
end SharpKL
