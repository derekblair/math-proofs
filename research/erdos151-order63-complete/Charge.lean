import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

open scoped BigOperators

namespace Erdős151Order63

/-- Positive sites have one unit of surplus. Each distributes exactly one charge.
Every other site can absorb its assigned charges, with a strict surplus in
capacity if it receives any. A nonpositive net deficit therefore forbids charges. -/
theorem balanced_after_charge {V : Type*} (s : Finset V)
    (deficit : V → ℤ) (charge : V → ℤ) (source : V → Prop) [DecidablePred source]
    (nonnegative : ∀ v ∈ s, 0 ≤ charge v)
    (at_source : ∀ v ∈ s, source v → deficit v = -1 ∧ charge v = 0)
    (at_other : ∀ v ∈ s, ¬ source v → charge v ≤ deficit v ∧
       (0 < charge v → charge v < deficit v))
    (conserve : (∑ v ∈ s, charge v) = ∑ v ∈ s, (if source v then (1 : ℤ) else 0))
    (net : (∑ v ∈ s, deficit v) ≤ 0) :
    ∀ v ∈ s, ¬ source v ∧ deficit v = 0 ∧ charge v = 0 := by
  let gap : V → ℤ := fun v => deficit v + (if source v then 1 else 0) - charge v
  have gaps : ∀ v ∈ s, 0 ≤ gap v := by
    intro v hv
    by_cases hs : source v
    · rcases at_source v hv hs with ⟨h₀,h₁⟩
      simp [gap, hs, h₀, h₁]
    · have h := (at_other v hv hs).1
      simp [gap, hs]
      omega
  have gsum : (∑ v ∈ s, gap v) ≤ 0 := by
    change (∑ v ∈ s, (deficit v + (if source v then 1 else 0) - charge v)) ≤ 0
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, conserve]
    omega
  have gzero : ∀ v ∈ s, gap v = 0 := by
    intro v hv
    have h := Finset.single_le_sum gaps hv
    have h' := gaps v hv
    omega
  have cnone : ∀ v ∈ s, charge v = 0 := by
    intro v hv
    by_cases hs : source v
    · exact (at_source v hv hs).2
    · have hg := gzero v hv
      have h := (at_other v hv hs).2
      have hn := nonnegative v hv
      simp [gap, hs] at hg
      omega
  have sc : (∑ v ∈ s, (if source v then (1 : ℤ) else 0)) = 0 := by
    rw [← conserve]
    exact Finset.sum_eq_zero cnone
  intro v hv
  have ns : ¬ source v := by
    intro hs
    have h := Finset.single_le_sum (f := fun x => if source x then (1 : ℤ) else 0)
      (fun x _ => by by_cases h : source x <;> simp [h]) hv
    simp [sc, hs] at h
  refine ⟨ns, ?_, cnone v hv⟩
  simpa [gap, ns, cnone v hv] using gzero v hv

#print axioms balanced_after_charge

end Erdős151Order63
