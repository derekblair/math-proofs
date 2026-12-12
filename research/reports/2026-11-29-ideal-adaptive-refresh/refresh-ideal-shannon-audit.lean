import Mathlib
open Finset
namespace IdealPartitionScatter
theorem chiBound {A : Type*} (F : Finset A) (q v : A → ℝ) (bias : ℝ)
    (hq : ∀ z ∈ F, 0 < q z) (hs : ∑ z ∈ F, q z = 1)
    (hvar : ∀ z ∈ F, v z ≤ bias^2*q z*(1-q z)) :
    (∑ z ∈ F, v z / q z) ≤ bias^2*((F.card : ℝ)-1) := by
  calc
    _ ≤ ∑ z ∈ F, bias^2*(1-q z) := by
      apply Finset.sum_le_sum
      intro z hz
      apply (div_le_iff₀ (hq z hz)).2
      have h := hvar z hz
      nlinarith only [h]
    _ = bias^2*((F.card : ℝ)-1) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hs]
      simp
end IdealPartitionScatter
#print axioms IdealPartitionScatter.chiBound
