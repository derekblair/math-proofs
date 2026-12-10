import MathProofs.FranklHeightSix.Basic

/-!
# Deleting a coordinate

If `A ↦ A.erase a` is injective on a counterexample `F` and `{a}` is not a member, then the
image is again a counterexample of the same height bound, with the same number of members and
universe `(ground F).erase a`. Deletion is a union homomorphism, and an injective union
homomorphism reflects inclusion, so chains pull back to chains.

Two of PR #138's minimality steps use this: Tian's separation lemma (two coordinates with the
same occurrences) and the large-closure lemma of `EXCLUDE-FLOOR.md` (a coordinate whose
principal complement has at least three points).
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)} {a : α}

/-- An injective deletion reflects inclusion between members. -/
theorem subset_of_erase_subset (hcl : UnionClosed F)
    (hinj : Set.InjOn (·.erase a) (F : Set (Finset α))) {A B : Finset α} (hA : A ∈ F)
    (hB : B ∈ F) (hAB : A.erase a ⊆ B.erase a) : A ⊆ B := by
  have hU : (A ∪ B).erase a = B.erase a := by
    rw [erase_union_distrib]; exact union_eq_right.2 hAB
  have := hinj (mem_coe.2 (hcl _ hA _ hB)) (mem_coe.2 hB) hU
  exact this ▸ subset_union_left

theorem ground_image_erase (F : Finset (Finset α)) (a : α) :
    ground (F.image (·.erase a)) = (ground F).erase a := by
  ext z
  simp only [mem_ground, mem_image, mem_erase]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hz⟩
    rw [mem_erase] at hz
    exact ⟨hz.1, A, hA, hz.2⟩
  · rintro ⟨hza, A, hA, hz⟩
    exact ⟨_, ⟨A, hA, rfl⟩, mem_erase.2 ⟨hza, hz⟩⟩

/-- Deleting a coordinate injectively keeps a counterexample a counterexample. -/
theorem Counterexample.image_erase (hF : Counterexample h F)
    (hinj : Set.InjOn (·.erase a) (F : Set (Finset α))) (hsing : ({a} : Finset α) ∉ F) :
    Counterexample h (F.image (·.erase a)) := by
  have hcard : (F.image (·.erase a)).card = F.card := card_image_of_injOn hinj
  refine ⟨hF.nonempty.image _, ?_, ?_, ?_, ?_⟩
  · -- members stay nonempty
    intro D hD
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hD
    rw [nonempty_iff_ne_empty, Ne, erase_eq_empty_iff]
    rintro (h0 | h1)
    · exact (hF.members A hA).ne_empty h0
    · exact hsing (h1 ▸ hA)
  · -- union-closed
    intro D hD E hE
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hD
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hE
    rw [← erase_union_distrib]
    exact mem_image_of_mem _ (hF.closed _ hA _ hB)
  · -- chains pull back to chains of the same size
    intro C hC hch
    let C' := F.filter (fun A => A.erase a ∈ C)
    have himg : C'.image (·.erase a) = C := by
      ext D
      simp only [C', mem_image, mem_filter]
      constructor
      · rintro ⟨A, ⟨_, hD⟩, rfl⟩; exact hD
      · intro hD
        obtain ⟨A, hA, rfl⟩ := mem_image.1 (hC hD)
        exact ⟨A, ⟨hA, hD⟩, rfl⟩
    have hinj' : Set.InjOn (·.erase a) (C' : Set (Finset α)) :=
      hinj.mono (fun A hA => (mem_filter.1 (mem_coe.1 hA)).1)
    have hcC : C.card = C'.card := by rw [← himg, card_image_of_injOn hinj']
    have hch' : IsChain (· ⊆ ·) (C' : Set (Finset α)) := by
      intro A hA B hB hne
      have hA' := mem_filter.1 (mem_coe.1 hA)
      have hB' := mem_filter.1 (mem_coe.1 hB)
      have hne' : A.erase a ≠ B.erase a := fun e => hne (hinj (mem_coe.2 hA'.1) (mem_coe.2 hB'.1) e)
      rcases hch (mem_coe.2 hA'.2) (mem_coe.2 hB'.2) hne' with h1 | h1
      · exact Or.inl (subset_of_erase_subset hF.closed hinj hA'.1 hB'.1 h1)
      · exact Or.inr (subset_of_erase_subset hF.closed hinj hB'.1 hA'.1 h1)
    rw [hcC]
    exact hF.height C' (filter_subset _ _) hch'
  · -- frequencies do not increase
    intro z
    rw [hcard]
    have hle : freq (F.image (·.erase a)) z ≤ freq F z := by
      unfold freq
      have hsub : (F.image (·.erase a)).filter (z ∈ ·) ⊆
          (F.filter (z ∈ ·)).image (·.erase a) := by
        intro D hD
        obtain ⟨hD1, hz⟩ := mem_filter.1 hD
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hD1
        exact mem_image_of_mem _ (mem_filter.2 ⟨hA, mem_of_mem_erase hz⟩)
      exact (card_le_card hsub).trans card_image_le
    have := hF.noMajority z
    omega

end FranklHeightSix
