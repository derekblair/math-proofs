import Mathlib

theorem adjModuleCDF {ι : Type*} (s : Finset ι)
    (w a b : ι → ℚ) (d : ℚ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hs : ∑ j ∈ s, w j = 1)
    (h : ∀ j ∈ s, b j - a j ≤ d) :
    (∑ j ∈ s, w j * b j) - (∑ j ∈ s, w j * a j) ≤ d := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ s, w j * d := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h j hj) (hw j hj)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

theorem adjModuleChainTransfer {u v z t : ℚ} (_ht : t ≤ 1 / 2)
    (hu : u < 1 / 2) (hv : 1 / 2 < v)
    (hz : z ≤ u) (hGap : v - z ≤ 1 - 2 * t) :
    (t ≤ u ∧ u ≤ 1 - t) ∨ (t ≤ v ∧ v ≤ 1 - t) := by
  by_cases h : t ≤ u
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem ladderCounts {A C D : ℕ} (hC : 0 < C) (hAC : C < A) (hD : D ≤ C) :
    2 * A < 2 * A + C ∧ 2 * A + C < 3 * A ∧
    3 * C < 2 * A + C ∧ 3 * D < 2 * A + C := by omega

#print axioms adjModuleCDF
#print axioms adjModuleChainTransfer
#print axioms ladderCounts
