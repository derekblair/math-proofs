import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace DyadicCycleCount

/-- Group the product of a left-row-dependent and right-column-dependent
entry on one fixed tag block. -/
theorem oneTaggedBlock {L R K : Type*} [Semiring K]
    (left : Finset L) (right : Finset R) (out : L → K) (inc : R → K) :
    (∑ i ∈ left, ∑ j ∈ right, out i * inc j) =
        (∑ i ∈ left, out i) * (∑ j ∈ right, inc j) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

/-- The full mixed term equals a product of the two separate sums
on each occupied tag rectangle. Empty tag fibers can be included. -/
theorem groupMixedTerm
    {L R A B K : Type*} [DecidableEq A] [DecidableEq B] [Semiring K]
    (left : Finset L) (right : Finset R) (as : Finset A) (bs : Finset B)
    (a : L → A) (b : R → B) (hA : ∀ i ∈ left, a i ∈ as)
    (hB : ∀ j ∈ right, b j ∈ bs) (out : L → B → K) (inc : A → R → K) :
    (∑ i ∈ left, ∑ j ∈ right, out i (b j) * inc (a i) j) =
      ∑ x ∈ as, ∑ y ∈ bs,
      (∑ i ∈ left with a i = x, out i y) *
        (∑ j ∈ right with b j = y, inc x j) := by
  rw [← Finset.sum_fiberwise_of_maps_to hA]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to hB]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm, ← oneTaggedBlock]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]

end DyadicCycleCount

namespace DyadicCycleCount

/-- Apply the original regrouping to the actual entries of XB and BY, with
B(i,j) = β(a(i),b(j)). Both index sets of tags are computed from the shores. -/
theorem occupiedMixedTrace
    {L R A B K : Type*} [DecidableEq A] [DecidableEq B] [Semiring K]
    (left : Finset L) (right : Finset R) (a : L → A) (b : R → B)
    (β : A → B → K) (X : L → L → K) (Y : R → R → K) :
    (∑ i ∈ left, ∑ j ∈ right,
      (∑ k ∈ left, X i k * β (a k) (b j)) *
      (∑ l ∈ right, β (a i) (b l) * Y l j)) =
    ∑ x ∈ left.image a, ∑ y ∈ right.image b,
      (∑ i ∈ left with a i = x, ∑ k ∈ left, X i k * β (a k) y) *
      (∑ j ∈ right with b j = y, ∑ l ∈ right, β x (b l) * Y l j) :=
  groupMixedTerm left right _ _ a b
    (fun _ hi => Finset.mem_image_of_mem a hi) (fun _ hj => Finset.mem_image_of_mem b hj)
    (fun i y => ∑ k ∈ left, X i k * β (a k) y)
    (fun x j => ∑ l ∈ right, β x (b l) * Y l j)

end DyadicCycleCount
