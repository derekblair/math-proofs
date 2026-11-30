import Mathlib

namespace RankWindowArithmetic

/-- All integral upper bounds on flow increments are preserved by
rounding the prefix potentials down. -/
theorem floor_increment {a b : ℝ} {C : ℤ}
    (lo : a ≤ b) (hi : b ≤ a+C) :
    ⌊a⌋ ≤ ⌊b⌋ ∧ ⌊b⌋ ≤ ⌊a⌋+C := by
  refine ⟨Int.floor_mono lo, ?_⟩
  have h := Int.floor_mono hi
  simpa only [Int.floor_add_intCast] using h

theorem floor_window {v : ℝ} {L U : ℤ} (lo : (L:ℝ) ≤ v) (hi : v ≤ (U:ℝ)) :
    L ≤ ⌊v⌋ ∧ ⌊v⌋ ≤ U := by
  constructor
  · simpa using Int.floor_mono lo
  · simpa using Int.floor_mono hi

/-- Once Wilson's reflection gives a product of factorials, a signed
slack and its complementary unsigned slack contribute -1, not a
weight depending on the slack amount. -/
theorem constant_slack_weight {K : Type*} [Field K]
    (u : ℕ) (a b : K) (h : a*b=(-1)^(u+1)) :
    (-1)^u * a⁻¹ * b⁻¹ = -1 := by
  have nz : (-1 : K)^u ≠ 0 := pow_ne_zero _ (by simp)
  calc
    (-1)^u * a⁻¹ * b⁻¹ = (-1)^u * (a*b)⁻¹ := by
      rw [mul_inv_rev]
      ring
    _ = -1 := by rw [h,pow_succ,mul_inv_rev]; simp [nz]

#print axioms floor_increment
#print axioms floor_window
#print axioms constant_slack_weight
end RankWindowArithmetic
