import Mathlib.Tactic

namespace StretchCountArithmetic

open scoped BigOperators

/-- The number of tokens at depth j is at most M^j when every arity is at most M. -/
theorem level_bound (r M : ℕ) (N : ℕ → ℕ)
    (h0 : N 0 = 1) (hs : ∀ j < r, N (j+1) ≤ M * N j) :
    ∀ j ≤ r, N j ≤ M^j := by
  intro j
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    intro hj
    rw [pow_succ, mul_comm]
    exact (hs j (by omega)).trans (Nat.mul_le_mul_left M (ih (by omega)))

theorem weighted_levels (r M : ℕ) (N w : ℕ → ℕ)
    (h0 : N 0 = 1) (hs : ∀ j < r, N (j+1) ≤ M * N j) :
    (∑ j ∈ Finset.range (r+1), w j * N j) ≤
      ∑ j ∈ Finset.range (r+1), w j * M^j := by
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left (w j) (level_bound r M N h0 hs j (by simpa using hj))

#print axioms level_bound
#print axioms weighted_levels
end StretchCountArithmetic
