import Mathlib.Tactic

namespace AdaptivePadBudget

open scoped BigOperators

/-- Summing transcript branches with an L-label guessing factor. -/
theorem transcript_budget {ι : Type*} (S : Finset ι)
    (L : ℝ) (actual bound : ι → ℝ)
    (h : ∀ i ∈ S, actual i ≤ L * bound i) :
    ∑ i ∈ S, actual i ≤ L * (∑ i ∈ S, bound i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- Bounding each possible survivor set by the worst product. -/
theorem uniform_budget {ι : Type*} (S : Finset ι)
    (p : ι → ℝ) (g : ℝ) (h : ∀ i ∈ S, p i ≤ g) :
    ∑ i ∈ S, p i ≤ S.card * g := by
  calc
    ∑ i ∈ S, p i ≤ ∑ i ∈ S, g := Finset.sum_le_sum h
    _ = (S.card : ℝ) * g := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Classical erasure witness: k retained blocks after adaptive releases. -/
def erasureGuess (n k M : Nat) (q : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (n+1),
    (n.choose j : ℚ) * q^j * (1-q)^(n-j) * (1/(M:ℚ))^(k-j)

theorem iid_four_labels :
    erasureGuess 2 1 4 (1/2) = 13/16 ∧
      (1/2 : ℚ) + (1-1/2)/4 = 5/8 := by
  norm_num [erasureGuess, Finset.sum_range_succ]

theorem joint_xor_one_bit :
    erasureGuess 2 1 4 (1/2) * (1/2 : ℚ)^(1-1) = 13/16 ∧
      ((1/2 : ℚ) + (1-1/2)/4) * (1/2) = 5/16 := by
  norm_num [erasureGuess, Finset.sum_range_succ]

#print axioms transcript_budget
#print axioms uniform_budget
#print axioms iid_four_labels
#print axioms joint_xor_one_bit
end AdaptivePadBudget
