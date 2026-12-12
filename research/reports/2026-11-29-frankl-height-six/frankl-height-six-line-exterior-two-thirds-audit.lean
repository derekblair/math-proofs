import Mathlib

namespace FranklLineExterior

open scoped BigOperators

/-- Fix one exterior label. The total cross incidences consist of a
full-line contribution and at most one incidence per proper trace. -/
theorem cross_sum_le_full_line_add_remainder {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (H : Finset α) (y : α)
    (htrace : ∀ A ∈ G, ¬ H ⊆ A → (H ∩ A).card ≤ 1) :
    (∑ x ∈ H, (G.filter fun A => x ∈ A ∧ y ∈ A).card)
      ≤ H.card * (G.filter fun A => H ⊆ A ∧ y ∈ A).card
        + (G.filter fun A => ¬ H ⊆ A).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A ha
  rw [← Finset.card_filter]
  by_cases hH : H ⊆ A
  · by_cases hy : y ∈ A
    · simpa [hH, hy] using (Finset.card_mono (Finset.filter_subset (fun x => x ∈ A) H))
    · simp [hH, hy]
  · have sub : (H.filter fun x => x ∈ A ∧ y ∈ A) ⊆ H ∩ A := by
      intro x hx
      obtain ⟨hxH, hxA, _⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨hxH, hxA⟩
    have h := (Finset.card_mono sub).trans (htrace A ha hH)
    simpa [hH] using h

#print axioms cross_sum_le_full_line_add_remainder
end FranklLineExterior
