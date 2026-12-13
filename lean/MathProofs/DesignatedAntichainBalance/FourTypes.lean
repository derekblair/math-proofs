import MathProofs.DesignatedAntichainBalance.FourDisjoint

/-!
# Six labels with at most four nonempty omission types

Section 1 of `balance-six-actual-census.md` gives a sufficient condition independent of the
ambient order. We use a transversal of the overlapping types and the disjoint-omission
theorem. No enumeration of posets or of membership profiles is needed.
-/

namespace DesignatedAntichainBalance

open Finset

section Transversal

variable {α : Type*} [DecidableEq α]

/-- A member of a family is active if it meets a different member. -/
private def Active (F : Finset (Finset α)) (A : Finset α) : Prop :=
  A ∈ F ∧ ∃ B ∈ F, B ≠ A ∧ ∃ x ∈ A, x ∈ B

/-- At most two points suffice to hit all active members of a family of at most four
sets of size at most two. In the difficult case two disjoint sets must each have a
neighbour among the first two sets. Either these neighbours give a matching or a
single set meets all four. -/
private theorem two_point_cover (F : Finset (Finset α)) (hF : F.card ≤ 4)
    (hsize : ∀ A ∈ F, A.card ≤ 2) :
    ∃ K : Finset α, K.card ≤ 2 ∧ ∀ A, Active F A → ∃ x ∈ A, x ∈ K := by
  by_cases ha : ∃ A, Active F A
  case neg => exact ⟨∅, by simp, fun A h => (ha ⟨A, h⟩).elim⟩
  obtain ⟨A, hA, B, hB, hBA, x, hxA, hxB⟩ := ha
  by_cases hc : ∃ C, Active F C ∧ C ≠ A ∧ C ≠ B
  case neg =>
    refine ⟨{x}, by simp, fun E hE => ⟨x, ?_, by simp⟩⟩
    by_contra hn
    exact hc ⟨E, hE, fun e => hn (e.symm ▸ hxA), fun e => hn (e.symm ▸ hxB)⟩
  obtain ⟨C, ⟨hC, U, hU, hUC, y, hyC, hyU⟩, hCA, hCB⟩ := hc
  by_cases hd : ∃ D, Active F D ∧ D ≠ A ∧ D ≠ B ∧ D ≠ C
  case neg =>
    refine ⟨{x,y}, card_le_two, fun E hE => ?_⟩
    have h : E = A ∨ E = B ∨ E = C := by
      by_contra! hn
      exact hd ⟨E, hE, hn⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨x, hxA, by simp⟩
    · exact ⟨x, hxB, by simp⟩
    · exact ⟨y, hyC, by simp⟩
  obtain ⟨D, ⟨hD, V, hV, hVD, z, hzD, hzV⟩, hDA, hDB, hDC⟩ := hd
  have hall : ∀ E ∈ F, E = A ∨ E = B ∨ E = C ∨ E = D := by
    have hsub : ({D,C,B,A} : Finset (Finset α)) ⊆ F := by
      simp [insert_subset_iff, hA, hB, hC, hD]
    have heq := eq_of_subset_of_card_le hsub (by
      simpa [hBA, hCA, hCB, hDA, hDB, hDC] using hF)
    intro E hE
    rw [← heq] at hE
    simp only [mem_insert, mem_singleton] at hE
    tauto
  by_cases hmeet : ∃ w ∈ C, w ∈ D
  · obtain ⟨w, hwC, hwD⟩ := hmeet
    refine ⟨{x,w}, card_le_two, fun E hE => ?_⟩
    rcases hall E hE.1 with rfl | rfl | rfl | rfl
    · exact ⟨x, hxA, by simp⟩
    · exact ⟨x, hxB, by simp⟩
    · exact ⟨w, hwC, by simp⟩
    · exact ⟨w, hwD, by simp⟩
  have hUab : U = A ∨ U = B := by
    rcases hall U hU with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hUC h).elim
    · exact (hmeet ⟨y, hyC, h ▸ hyU⟩).elim
  have hVab : V = A ∨ V = B := by
    rcases hall V hV with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hmeet ⟨z, h ▸ hzV, hzD⟩).elim
    · exact (hVD h).elim
  by_cases huv : U = V
  · have hxU : x ∈ U := hUab.elim (fun h => h.symm ▸ hxA) (fun h => h.symm ▸ hxB)
    refine ⟨U, hsize U hU, fun E hE => ?_⟩
    rcases hall E hE.1 with rfl | rfl | rfl | rfl
    · exact ⟨x, hxA, hxU⟩
    · exact ⟨x, hxB, hxU⟩
    · exact ⟨y, hyC, hyU⟩
    · exact ⟨z, hzD, huv.symm ▸ hzV⟩
  refine ⟨{y,z}, card_le_two, fun E hE => ?_⟩
  have h : E = U ∨ E = V ∨ E = C ∨ E = D := by
    have := hall E hE.1
    grind
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨y, hyU, by simp⟩
  · exact ⟨z, hzV, by simp⟩
  · exact ⟨y, hyC, by simp⟩
  · exact ⟨z, hzD, by simp⟩

end Transversal

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Distinct nonempty omissions pooled across the two sides, ignoring multiplicities. -/
noncomputable def omissionTypes (T : Finset α) : Finset (Finset α) :=
  ((lowerDist T ∪ upperDist T).image (omissionSet T)).erase ∅

/-- The four-type criterion for cap-two antichains of size at least six, with the
same explicit margin as for disjoint omissions. -/
theorem six_four_types_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 6 ≤ T.card) (hcount : (omissionTypes T).card ≤ 4) :
    HasBalanceMargin T (1 / 3 + 1 / (18 *
      ((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) := by
  have hsize : ∀ A ∈ omissionTypes T, A.card ≤ 2 := by
    intro A hA
    obtain ⟨d, hd, rfl⟩ := mem_image.1 (mem_erase.1 hA).2
    exact (mem_union.1 hd).elim (hcaps.1 d) (hcaps.2 d)
  obtain ⟨K, hk, hit⟩ := two_point_cover _ hcount hsize
  have hk' : (K ∩ T).card ≤ 2 := (card_le_card inter_subset_left).trans hk
  refine overlap_budget_balance hT hcaps (K := K ∩ T) inter_subset_right (by omega) ?_
  intro x y hxy
  have hmem : ∀ d ∈ lowerDist T ∪ upperDist T, ∀ z ∈ omissionSet T d,
      omissionSet T d ∈ omissionTypes T := fun d hd z hz =>
    mem_erase.2 ⟨nonempty_iff_ne_empty.1 ⟨z, hz⟩, mem_image_of_mem _ hd⟩
  have hactive : Active (omissionTypes T) {x.1, y.1} := by
    have side : ∀ F ⊆ lowerDist T ∪ upperDist T, ∀ a ∈ F, ∀ b ∈ F,
        omissionSet T a = {x.1, y.1} → omissionSet T a ≠ omissionSet T b →
        (omissionSet T a ∩ omissionSet T b).Nonempty → Active (omissionTypes T) {x.1, y.1} := by
      rintro F hF a ha b hb heq hne ⟨z, hz⟩
      obtain ⟨hza, hzb⟩ := mem_inter.1 hz
      rw [← heq]
      exact ⟨hmem a (hF ha) z hza, _, hmem b (hF hb) z hzb, hne.symm, z, hza, hzb⟩
    rcases hxy.2 with ⟨a, ha, b, hb, heq, hne, hi⟩ | ⟨a, ha, b, hb, heq, hne, hi⟩
    · exact side _ subset_union_left a ha b hb heq hne hi
    · exact side _ subset_union_right a ha b hb heq hne hi
  obtain ⟨z, hz, hzK⟩ := hit _ hactive
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Or.inl (mem_inter.2 ⟨hzK, x.2⟩)
  · exact Or.inr (mem_inter.2 ⟨hzK, y.2⟩)

end DesignatedAntichainBalance
