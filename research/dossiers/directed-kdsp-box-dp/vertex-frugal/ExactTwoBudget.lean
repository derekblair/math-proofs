import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
open scoped BigOperators
namespace VertexFrugalFrontier
variable {V L : Type*} [DecidableEq V] [DecidableEq L]

def stratum (U : Finset V) (owners : V → Finset L) (E : Finset L) :=
  U.filter fun v => owners v = E

/-- Pair-exclusive vertices do not create duplicate history bits. -/
theorem exclusive_disjoint (U : Finset V) (owners : V → Finset L)
    {E F : Finset L} (h : E ≠ F) :
    Disjoint (stratum U owners E) (stratum U owners F) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  exact h ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2)

/-- Greedy forest weights are the additive history savings. -/
theorem savings_identity {E : Type*} [DecidableEq E]
    (H T : Finset E) (sub : T ⊆ H) (full bucket : E → ℤ) :
    (∑ e ∈ T, bucket e) + (∑ e ∈ H \ T, full e) +
      (∑ e ∈ T, (full e-bucket e)) = ∑ e ∈ H, full e := by
  have h := sum_sdiff (f := full) sub
  rw [sum_sub_distrib]
  -- `abel` simplifies integer addition, using the disjoint sum identity.
  rw [← h]
  abel

/-- A retained global bit recognizes every collision at a globally marked
vertex, independently of the commodity that previously consumed it. -/
theorem global_history (G used : Finset V) (v : V) (h : v ∈ G) :
    (v ∈ used ∩ G) ↔ v ∈ used := by simp [h]

#print axioms exclusive_disjoint
#print axioms savings_identity
#print axioms global_history
end VertexFrugalFrontier
