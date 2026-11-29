import Mathlib.Data.Finset.Basic
import Mathlib.Order.WellFounded

open Finset
namespace PairLevelFrontier

variable {V : Type*} [DecidableEq V]

/-- Advancing an earlier token (ties permitted) cannot move the pair
frontier back, and all consumed levels stay at or below it. -/
theorem all_below_step (level : V → ℤ) (U : Finset V) (v : V) (a b a' : ℤ)
    (ordered : a ≤ b) (advance : a ≤ a') (here : level v=a)
    (inv : ∀ x ∈ U, level x ≤ min a b) :
    ∀ x ∈ insert v U, level x ≤ min a' b := by
  have q : a≤min a' b := le_min advance ordered
  intro x hx
  rcases mem_insert.mp hx with h | h
  · simpa [h,here] using q
  · exact (inv x h).trans ((min_le_left a b).trans q)

/-- If the minimum rises, the entire old bucket can be forgotten. At
a tie, its update consists exactly of inserting the consumed vertex. -/
theorem frontier_update (level : V → ℤ) (U : Finset V) (v : V) (a b a' : ℤ)
    (ordered : a ≤ b) (advance : a ≤ a') (here : level v=a)
    (inv : ∀ x ∈ U, level x ≤ min a b) :
    ((insert v U).filter (fun x => level x = min a' b)) =
      if min a' b = a then insert v (U.filter (fun x => level x = a)) else ∅ := by
  have hab : min a b = a := min_eq_left ordered
  have hq : a≤min a' b := le_min advance ordered
  by_cases h : min a' b = a
  · ext x
    simp only [h, if_pos, mem_filter, mem_insert]
    constructor
    · rintro ⟨eq | hu, hv⟩
      · exact Or.inl eq
      · exact Or.inr ⟨hu,hv⟩
    · intro hm
      rcases hm with eq | ⟨hu,hv⟩
      · exact ⟨Or.inl eq, eq.symm ▸ here⟩
      · exact ⟨Or.inr hu,hv⟩
  · simp only [h, if_false]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have xle : level x≤a := by
      rcases mem_insert.mp hx with hh | hh
      · simpa [hh,here]
      · simpa [hab] using inv x hh
    exact h (le_antisymm (he ▸ xle) hq)

/-- Under the history invariant, a future candidate cannot collide
with anything older than the stored frontier bucket. -/
theorem no_forgotten_collision (level : V → ℤ) (U : Finset V) (v : V)
    (a b : ℤ) (iv : ∀ x ∈ U, level x≤min a b)
    (future : min a b≤level v)
    (safe : v ∉ U.filter (fun x => level x = min a b)) : v∉U := by
  intro h
  exact safe (mem_filter.mpr ⟨h, le_antisymm (iv v h) future⟩)

/-- The blocked-by relation can be oriented on a finite forest.
Here its well-foundedness (the outer undirected graph argument) is
an explicit input and yields a selectable live token. -/
theorem live_sink {L : Type*} {blockedBy : L → L → Prop}
    {S : Set L} (hS : S.Nonempty) (acyc : WellFounded blockedBy) :
    ∃ a ∈ S, ∀ b ∈ S, ¬blockedBy b a :=
  acyc.has_min S hS

#print axioms all_below_step
#print axioms frontier_update
#print axioms no_forgotten_collision
#print axioms live_sink
end PairLevelFrontier
