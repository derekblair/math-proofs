import SharpKLBothSignsUpTo32
import SharpKLBothSignsLargeOrder
import SharpKLInwardFinite65to128Complete

namespace SharpKL
open Real Set

/-- Both signs, on every probability and tilt, for all orders already certified
at the two ends of the sample-size range. -/
theorem both_signs_sharp_certified_orders {n : ℕ} (hn : 0<n)
    (hN : n≤128 ∨ 1024≤n) {p a : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 ∧
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a)≤2/exp 1 := by
  rcases hN with hN|hN
  · by_cases h₀ : n≤32
    · exact both_signs_up_to_32 hn h₀ hp.1 hp.2 ha.1 ha.2
    apply both_signs_sharp_of_inward hn _ hp ha
    intro q b hq hq' hb
    by_cases h₁ : n≤64
    · exact inward_complete_33to64 ⟨by omega,h₁⟩ hq hq' hb
    · exact inward_complete_65to128 ⟨by omega,hN⟩ hq hq' hb
  · exact both_signs_sharp_large_order hN hp ha

#print axioms both_signs_sharp_certified_orders
end SharpKL
