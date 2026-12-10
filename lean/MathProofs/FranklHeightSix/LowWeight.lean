import MathProofs.FranklHeightSix.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# The low-weight lemma (`EXCLUDE-FLOOR.md`, "The low-weight contradiction")

A nonempty union-closed family `G` of sets with at least three points each, whose total excess
`∑ (|D| - 3)` is at most three, has at most six members.

Let `T = ⋃ G ∈ G`, with `m = |T|`. The top spends `m - 3` of the excess, and every other member
with four or more points spends at least one more, so at most `6 - m` such members exist.
* If `m ≤ 4`, every other member is a triple inside `T`, and there are at most `C(4, 3) = 4`.
* If `m ≥ 5`, pick `p ∈ T` such that the only possible other member with four or more points is
  `T \ {p}` (it exists only when `m = 5`). Each triple `D` misses a point of `T \ {p}`, and two
  distinct triples cannot miss the same such point `q`: their union has four or more points and
  misses `q`, so it is neither `T` nor `T \ {p}`. Hence at most `m - 1` triples, and
  `|G| ≤ 1 + (m - 1) + (6 - m) = 6`.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Low-weight lemma.** A nonempty union-closed family of sets of size at least three with
`∑ |D| ≤ 3|G| + 3` has at most six members. -/
theorem card_le_six_of_low_weight {G : Finset (Finset α)} (hcl : UnionClosed G)
    (hne : G.Nonempty) (h3 : ∀ D ∈ G, 3 ≤ D.card) (hw : ∑ D ∈ G, D.card ≤ 3 * G.card + 3) :
    G.card ≤ 6 := by
  have hT : ground G ∈ G := hcl.ground_mem hne
  have hsub : ∀ D ∈ G, D ⊆ ground G := fun D hD => subset_ground hD
  have hGcard : (G.erase (ground G)).card + 1 = G.card := card_erase_add_one hT
  have hsum : (ground G).card + ∑ D ∈ G.erase (ground G), D.card = ∑ D ∈ G, D.card :=
    add_sum_erase G card hT
  -- the other members are proper subsets of the top
  have hlt : ∀ D ∈ G.erase (ground G), D.card < (ground G).card := fun D hD =>
    card_lt_card (ssubset_of_subset_of_ne (hsub D (mem_of_mem_erase hD)) (ne_of_mem_erase hD))
  -- triples and larger members among the others
  set E3 := (G.erase (ground G)).filter (fun D => D.card = 3) with hE3
  set E4 := (G.erase (ground G)).filter (fun D => ¬D.card = 3) with hE4
  have hsplit : E3.card + E4.card = (G.erase (ground G)).card :=
    card_filter_add_card_filter_not _
  have hsumE : ∑ D ∈ E3, D.card + ∑ D ∈ E4, D.card = ∑ D ∈ G.erase (ground G), D.card :=
    sum_filter_add_sum_filter_not _ _ _
  have hsum3 : ∑ D ∈ E3, D.card = E3.card * 3 :=
    sum_const_nat fun D hD => (mem_filter.1 hD).2
  have hsum4 : E4.card • 4 ≤ ∑ D ∈ E4, D.card := by
    refine card_nsmul_le_sum _ _ _ fun D hD => ?_
    have := mem_filter.1 hD
    have := h3 D (mem_of_mem_erase this.1)
    omega
  rw [smul_eq_mul] at hsum4
  have hm3 := h3 _ hT
  have key : (ground G).card + E4.card ≤ 6 := by omega
  by_cases hm : (ground G).card ≤ 4
  · -- every other member is a triple inside the top
    have hE : G.erase (ground G) ⊆ (ground G).powersetCard 3 := by
      intro D hD
      rw [mem_powersetCard]
      exact ⟨hsub D (mem_of_mem_erase hD), by
        have := h3 D (mem_of_mem_erase hD); have := hlt D hD; omega⟩
    have hc := card_le_card hE
    rw [card_powersetCard] at hc
    have : (ground G).card.choose 3 ≤ 4 := by
      rcases (show (ground G).card = 3 ∨ (ground G).card = 4 by omega) with h | h <;>
        rw [h] <;> decide
    omega
  · -- a point `p` of the top below which lies every larger non-top member
    obtain ⟨p, hpT, hp⟩ : ∃ p ∈ ground G, ∀ Q ∈ E4, (ground G).erase p ⊆ Q := by
      rcases E4.eq_empty_or_nonempty with h0 | ⟨Q, hQ⟩
      · obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < (ground G).card)
        exact ⟨p, hp, by simp [h0]⟩
      · have hQE := mem_filter.1 hQ
        have hQG := mem_of_mem_erase hQE.1
        have hQ4 := h3 Q hQG
        have hQlt := hlt Q hQE.1
        have hE4 : E4.card ≤ 1 := by omega
        obtain ⟨p, hpT, hpQ⟩ := exists_of_ssubset
          (ssubset_of_subset_of_ne (hsub Q hQG) (ne_of_mem_erase hQE.1))
        refine ⟨p, hpT, fun Q' hQ' => ?_⟩
        rw [card_le_one.1 hE4 Q' hQ' Q hQ]
        have hQsub : Q ⊆ (ground G).erase p := fun z hz =>
          mem_erase.2 ⟨fun e => hpQ (e ▸ hz), hsub Q hQG hz⟩
        have hpos : 1 ≤ E4.card := card_pos.2 ⟨Q, hQ⟩
        have hcard : ((ground G).erase p).card ≤ Q.card := by
          rw [card_erase_of_mem hpT]; omega
        rw [eq_of_subset_of_card_le hQsub hcard]
    -- each triple misses a point of the top other than `p`, and distinct triples miss distinct
    -- such points
    have hex : ∀ D ∈ E3, ∃ q ∈ (ground G).erase p, q ∉ D := by
      intro D hD
      have hD3 := (mem_filter.1 hD).2
      have h1 := le_card_sdiff D ((ground G).erase p)
      rw [card_erase_of_mem hpT] at h1
      obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < (((ground G).erase p) \ D).card)
      exact ⟨q, (mem_sdiff.1 hq).1, (mem_sdiff.1 hq).2⟩
    have : Nonempty α := ⟨p⟩
    choose! φ hφ using hex
    have hinj : Set.InjOn φ (E3 : Set (Finset α)) := by
      intro D₁ hD₁ D₂ hD₂ he
      have hD₁' := mem_coe.1 hD₁
      have hD₂' := mem_coe.1 hD₂
      by_contra hne
      obtain ⟨h1E, h13⟩ := mem_filter.1 hD₁'
      obtain ⟨h2E, h23⟩ := mem_filter.1 hD₂'
      have hq1 := hφ D₁ hD₁'
      have hq2 := hφ D₂ hD₂'
      rw [← he] at hq2
      have hUG : D₁ ∪ D₂ ∈ G := hcl _ (mem_of_mem_erase h1E) _ (mem_of_mem_erase h2E)
      have hqU : φ D₁ ∉ D₁ ∪ D₂ := by
        rw [mem_union, not_or]; exact ⟨hq1.2, hq2.2⟩
      have hUT : D₁ ∪ D₂ ≠ ground G := fun e => hqU (e ▸ mem_of_mem_erase hq1.1)
      have hU3 : ¬(D₁ ∪ D₂).card = 3 := by
        intro h
        apply hne
        have e1 : D₁ = D₁ ∪ D₂ := eq_of_subset_of_card_le subset_union_left (by omega)
        have e2 : D₂ = D₁ ∪ D₂ := eq_of_subset_of_card_le subset_union_right (by omega)
        exact e1.trans e2.symm
      exact hqU (hp _ (mem_filter.2 ⟨mem_erase.2 ⟨hUT, hUG⟩, hU3⟩) hq1.1)
    have hc := card_le_card_of_injOn φ (fun D hD => (hφ D (mem_coe.1 hD)).1) hinj
    rw [card_erase_of_mem hpT] at hc
    omega

/-- **The top's excess.** A nonempty union-closed family of sets with at least three points each
has total size at least `3|G| + |⋃ G| - 3`: the top `⋃ G` is a member, and every other member has
at least three points. -/
theorem top_weight {G : Finset (Finset α)} (hcl : UnionClosed G) (hne : G.Nonempty)
    (h3 : ∀ D ∈ G, 3 ≤ D.card) : 3 * G.card + (ground G).card ≤ ∑ D ∈ G, D.card + 3 := by
  have hT : ground G ∈ G := hcl.ground_mem hne
  have hsum : (ground G).card + ∑ D ∈ G.erase (ground G), D.card = ∑ D ∈ G, D.card :=
    add_sum_erase G card hT
  have hcard : (G.erase (ground G)).card + 1 = G.card := card_erase_add_one hT
  have hle : (G.erase (ground G)).card • 3 ≤ ∑ D ∈ G.erase (ground G), D.card :=
    card_nsmul_le_sum _ _ 3 fun D hD => h3 D (mem_of_mem_erase hD)
  rw [smul_eq_mul] at hle
  omega

end FranklHeightSix
