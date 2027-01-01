import MathProofs.HasseJump.BagSelectGrowth

/-! # Generating candidates directly inside the prefix

When the width trial is small, only one list is needed. Otherwise
choose the inside and outside names from disjoint parts of the prefix,
with the remaining budget limiting the number of outsiders.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset

variable {n k b p : ℕ} {L : Finset (Area n)} {U S : Area n}

def prefixOffers (L : Finset (Area n)) (b k : ℕ) (U : Area n) :=
  if k ≤ 3*b then localSets U k else
    localSets U (3*b) ∪ L.biUnion fun C =>
      (localSets (U ∩ C) k).biUnion fun T =>
        (localSets (U \ C) (min b (k - T.card))).image fun W => T ∪ W

theorem prefixOffers_mem (sub : S ⊆ U) (small : S.card ≤ k) (near : Near L b S) :
    S ∈ prefixOffers L b k U := by
  unfold prefixOffers
  split
  · exact local_mem sub small
  rcases near with low | ⟨C,m,low⟩
  · exact mem_union_left _ (local_mem sub low)
  have room : (S \ C).card ≤ k - (S ∩ C).card := by
    have eq := card_sdiff_add_card_inter S C
    omega
  refine mem_union_right _ (mem_biUnion.mpr ⟨C,m,mem_biUnion.mpr
    ⟨S ∩ C,local_mem (inter_subset_inter sub subset_rfl)
      ((card_le_card inter_subset_left).trans small),mem_image.mpr
        ⟨S \ C,local_mem (sdiff_subset_sdiff sub subset_rfl) (le_min low room),?_⟩⟩⟩)
  ext v
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

def prefixBound (u m p b k : ℕ) :=
  if k ≤ 3*b then (u+1)^k else listBound u m p b k

theorem prefixOffers_card (size : ∀ C ∈ L, C.card ≤ p) :
    (prefixOffers L b k U).card ≤ prefixBound U.card L.card p b k := by
  unfold prefixOffers prefixBound
  split
  · exact local_card _ _
  unfold listBound
  refine (card_union_le _ _).trans (Nat.add_le_add (local_card _ _) ?_)
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro C m
  have low := (local_card (U ∩ C) k).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ ((card_le_card inter_subset_right).trans (size C m))) k)
  refine (card_biUnion_le_card_mul _ _ ((U.card+1)^b) ?_).trans (Nat.mul_le_mul_right _ low)
  intro T _
  apply card_image_le.trans
  apply (local_card _ _).trans
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ (card_le_card sdiff_subset)) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (min_le_left _ _))

theorem prefixBound_le (u m : ℕ) (h : u ≤ n) :
    prefixBound u m p b k ≤ prefixBound n m p b k := by
  unfold prefixBound
  split
  · exact Nat.pow_le_pow_left (Nat.succ_le_succ h) _
  unfold listBound
  gcongr

end HasseJump.Frontier.Detour.Select
