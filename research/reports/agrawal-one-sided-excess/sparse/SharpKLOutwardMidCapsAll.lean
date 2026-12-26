import SharpKLOutwardMidJoin3

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem outward_mid_q32to256_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1)
    (hq : (n:ℝ)*p∈Icc 32 256) (hτ : a*((n:ℝ)*p)≤64) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  apply @midCapCert0 n p a hn hp hp' ha _ _ _
  · convert (show p∈Icc (0:ℝ) (1/2) from ⟨hp.le,hp'⟩) using 1 <;> norm_num
  · exact hq
  · convert (show a*((n:ℝ)*p)∈Icc (0:ℝ) 64 from ⟨mul_nonneg ha.1 (mul_nonneg (Nat.cast_nonneg _) hp.le),hτ⟩) using 1 <;> norm_num

#print axioms outward_mid_q32to256_sharp
end SharpKL
