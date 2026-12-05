import SharpKLOutwardCountCapsAll
import SharpKLBothSignsUpTo32

namespace SharpKL
open Real Set

/-- The outward branch is fully checked through 32 expected failures
even when the number of trials is arbitrary. -/
theorem outward_through_32_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1)
    (hq : (n:ℝ)*p≤32) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a)≤2/exp 1 := by
  have hp₁ : 0<1-p := by linarith only [hp']
  have hp₂ : 1-p<1 := by linarith only [hp]
  by_cases hN : n≤32
  · exact (both_signs_up_to_32 hn hN hp₁.le hp₂.le ha.1 ha.2).1
  by_cases hq₀ : (n:ℝ)*p≤11/8
  · have h : (n:ℝ)*(1-(1-p))≤11/8 := by
      rw [show 1-(1-p)=p by ring]; exact hq₀
    exact two_count_close_strip_sharp (by omega) hp₁ hp₂ ha.1 ha.2 h
  · exact outward_q11to32_sharp (by omega) hp hp' ha ⟨le_of_not_ge hq₀,hq⟩

#print axioms outward_through_32_sharp
end SharpKL
