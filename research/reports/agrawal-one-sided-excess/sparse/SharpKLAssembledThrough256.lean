import SharpKLAssembledCoverage
import SharpKLInwardFinite129to256Complete

namespace SharpKL
open Real Set

/-- The verified cap covers every sample size through 256 and every sample
size from 1024 onward, for both signs over all probabilities and tilts. -/
theorem both_signs_sharp_through256_or_large {n : ℕ} (hn : 0<n)
    (hN : n≤256 ∨ 1024≤n) {p a : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 ∧
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a)≤2/exp 1 := by
  rcases hN with hs|hl
  · by_cases hn₁ : n≤128
    · exact both_signs_sharp_certified_orders hn (.inl hn₁) hp ha
    exact both_signs_sharp_of_inward hn (inward_complete_129to256 ⟨by omega,hs⟩) hp ha
  · exact both_signs_sharp_large_order hl hp ha

#print axioms both_signs_sharp_through256_or_large
end SharpKL
