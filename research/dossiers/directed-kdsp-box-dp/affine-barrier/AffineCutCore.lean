import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AffineCutCore
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- After permuting coordinates, the maximal signed coefficient is first.
If it is positive, some other coefficient is negative by at least half
its magnitude. Apply to the negated normal if the maximum is negative. -/
theorem opposing_coefficient (a b c : K) (h : a+b+c=0) :
    b ≤ -a/2 ∨ c ≤ -a/2 := by
  by_contra hn
  push_neg at hn
  linarith [hn.1, hn.2]

/-- In the chart anchored at the spectator, test an earlier alternating
stage, at scale at least 64 times the stage bounding the intercept. -/
theorem opposite_sides (a b M s u t : K)
    (hM : 0 < M) (hu : 0 < u) (hs : 64*u ≤ s)
    (ha1 : M/2 ≤ a) (ha2 : a ≤ M)
    (hb1 : -M ≤ b) (hb2 : b ≤ -M/2)
    (ht1 : -(9/8)*M*u ≤ t) (ht2 : t ≤ (9/8)*M*u) :
    b*s + a*(s/8) < t ∧ t < a*s + b*(s/8) := by
  have h0 : 0 ≤ s := by linarith
  have hsu := mul_le_mul_of_nonneg_left hs (le_of_lt hM)
  have ham := mul_le_mul_of_nonneg_right ha1 h0
  have haM := mul_le_mul_of_nonneg_right ha2 h0
  have hbm := mul_le_mul_of_nonneg_right hb1 h0
  have hbM := mul_le_mul_of_nonneg_right hb2 h0
  have hMu := mul_pos hM hu
  constructor <;> linarith

#print axioms opposing_coefficient
#print axioms opposite_sides

end AffineCutCore
