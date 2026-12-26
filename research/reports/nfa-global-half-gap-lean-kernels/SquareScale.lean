import Mathlib

namespace NfaSquareScale

def scale (N : ℕ) : ℕ := N.sqrt+1

theorem covers (N : ℕ) : N ≤ scale N * scale N := by
  unfold scale
  exact (Nat.lt_succ_sqrt N).le

theorem scale_bounds {N : ℕ} (hN : 1 ≤ N) :
    (scale N : ℝ)+1 ≤ 3*Real.sqrt N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hroot : (1:ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by simpa using hn)
  have hns : ((N.sqrt : ℕ) : ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast (show N.sqrt^2≤N by simpa [pow_two] using Nat.sqrt_le N)
  unfold scale
  push_cast
  linarith

/-- A quadratic-length witness with score polynomial of degree 2d−1
gives a half-degree bound after same-residue shortening. Express the
fractional power as N^(d−1) times √N. -/
theorem half_degree_budget {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    ((scale N:ℝ)+1)^(2*d-1) ≤
      (3:ℝ)^(2*d-1) * (N:ℝ)^(d-1) * Real.sqrt N := by
  have h := pow_le_pow_left₀ (show 0 ≤ (scale N:ℝ)+1 by positivity)
    (scale_bounds hN) (2*d-1)
  refine h.trans_eq ?_
  rw [mul_pow, show 2*d-1=2*(d-1)+1 by omega,
    pow_add (Real.sqrt N), pow_mul (Real.sqrt N) 2, Real.sq_sqrt (by positivity), pow_one]
  ring

/-- Assembling the last arithmetic step, independently of how words
and the uniform shortening constant were constructed. -/
theorem transfer_bound {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (observed candidate C K : ℝ) (_hC : 0 ≤ C) (hK : 0 ≤ K)
    (hscore : candidate ≤ C*((scale N:ℝ)+1)^(2*d-1))
    (htransfer : observed ≤ K*candidate) :
    observed ≤ (K*C*3^(2*d-1))*(N:ℝ)^(d-1)*Real.sqrt N := by
  calc
    observed ≤ K*candidate := htransfer
    _ ≤ K*(C*((scale N:ℝ)+1)^(2*d-1)) := mul_le_mul_of_nonneg_left hscore hK
    _ ≤ K*(C*(3^(2*d-1)*(N:ℝ)^(d-1)*Real.sqrt N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (half_degree_budget hN hd) _hC) hK
    _ = _ := by ring

#print axioms covers
#print axioms half_degree_budget
#print axioms transfer_bound
end NfaSquareScale
