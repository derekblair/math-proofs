import MergeLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace MarkedTreeCut
open scoped BigOperators
universe u v w x s
variable {I : Type u} {J : Type v} {K : Type w} {Q : Type x} {A : Type s}
variable [Fintype I] [Fintype J] [Fintype K] [Fintype Q]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq Q]
variable [AddCommGroup A]

theorem mergeFlux_zero (p : I→J) : mergeFlux (C:=A) p 0 = 0 := by
  funext j
  unfold mergeFlux
  simp

theorem mergeFlux_comp (p : I→J) (q : J→K) (a : I→A) :
    mergeFlux q (mergeFlux p a) = mergeFlux (q ∘ p) a := by
  funext k
  calc
    (∑ j, if q j=k then ∑ i, if p i=j then a i else 0 else 0) =
       ∑ j, ∑ i, if q j=k ∧ p i=j then a i else 0 := by
         apply Finset.sum_congr rfl
         intro j _
         by_cases z : q j=k <;> simp [z]
    _ = ∑ i, ∑ j, if q j=k ∧ p i=j then a i else 0 := Finset.sum_comm
    _ = ∑ i, if (q∘p) i=k then a i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (p i)]
      · simp
      · intro j _ ne
        simp [Ne.symm ne]
      · simp

/-- This is the algebra of an actual compatible partition
coarsening. Each rooted block has a weight (or a defect) and
every refinement-to-coarsening map preserves it by summation.
Subsequent incidences can be collected on either side. -/
theorem coarser_zero_of_finer
    (p : I→J) (q : J→K) (r : K→Q)
    (a : I→A) (b : K→A)
    (fine : mergeFlux (q∘p) a + b = 0) :
    mergeFlux (r∘q) (mergeFlux p a) + mergeFlux r b = 0 := by
  rw [mergeFlux_comp p (r∘q)]
  have h : (r∘q)∘p = r∘(q∘p) := rfl
  rw [h,←mergeFlux_comp (q∘p) r,←mergeFlux_add,fine,mergeFlux_zero]

/-- A local internal vertex contribution at its mark also respects
the same pushforward, even if several rooted blocks later merge. -/
theorem mergeFlux_add_vertex (p : I→J) (v : I) (α : A) (a : I→A) :
    mergeFlux p (a+pointFlux v α) = mergeFlux p a+pointFlux (p v) α := by
  rw [mergeFlux_add,mergeFlux_point]

#print axioms mergeFlux_comp
#print axioms coarser_zero_of_finer
#print axioms mergeFlux_add_vertex
end MarkedTreeCut
