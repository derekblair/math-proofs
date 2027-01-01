import MathProofs.HasseJump.BagLeafDirections

/-! # A bounded directory of bag and component pairs

The second coordinate of a directory key is just one connected
component. Membership of a union of components is tested by querying
these keys separately. The entire next layer reads the previous layer.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U B C F : Area n} {R : Rows n}

def smallBags (U : Area n) (k : ℕ) :=
  (Select.localSets U (k+1)).filter fun B => B ⊆ U ∧ B.card ≤ k+1

theorem mem_smallBags : B ∈ smallBags U k ↔ B ⊆ U ∧ B.card ≤ k+1 := by
  rw [smallBags,mem_filter]
  exact ⟨And.right,fun h => ⟨Select.local_mem h.1 h.2,h⟩⟩

def pieces (G : Fin n → Fin n → Bool) (U B : Area n) :=
  (parts (induced G U) U B).toFinset

def directory (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) : Rows n :=
  (smallBags U k).biUnion fun B => (pieces G U B).image (Prod.mk B)

theorem mem_directory : (B,C) ∈ directory G U k ↔
    (B ⊆ U ∧ B.card ≤ k+1) ∧ C ∈ Guide.residual (induced G U) U B := by
  simp [directory,pieces,parts_eq,mem_smallBags]

theorem directory_card :
    (directory G U k).card ≤ (U.card+1)^(k+1) * U.card := by
  have bound : (smallBags U k).card ≤ (U.card+1)^(k+1) :=
    (card_filter_le _ _).trans (Select.local_card _ _)
  refine (card_biUnion_le_card_mul (smallBags U k)
    (fun B => (pieces G U B).image (Prod.mk B)) U.card ?_).trans
    (Nat.mul_le_mul_right _ bound)
  intro B _
  rw [pieces,parts_eq,Guide.residual]
  exact card_image_le.trans (card_image_le.trans (card_le_card sdiff_subset))

def query (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) (R : Rows n) : Query n :=
  fun B F => decide (B ⊆ F ∧ F ⊆ U ∧ B.card ≤ k+1 ∧
    ∀ C ∈ pieces G U B, (C ∩ F).Nonempty → C ⊆ F ∧ (B,C) ∈ R)

theorem query_iff : query G U k R B F = true ↔
    B ⊆ F ∧ F ⊆ U ∧ B.card ≤ k+1 ∧
    ∀ C ∈ Guide.residual (induced G U) U B, (C ∩ F).Nonempty → C ⊆ F ∧ (B,C) ∈ R := by
  simp only [query,pieces,parts_eq,decide_eq_true_eq]

def layer (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) : ℕ → Rows n
  | 0 => ∅
  | j+1 =>
    let R := layer G U k j
    (directory G U k).filter fun v =>
      ∃ D ∈ smallBags U k, D ⊆ v.1 ∪ v.2 ∧ (D ∩ v.2).Nonempty ∧
        allows G U v.1 (D,D ∪ v.2) = true ∧ query G U k R D (D ∪ v.2) = true

theorem layer_card (j : ℕ) : (layer G U k j).card ≤ (U.card+1)^(k+1) * U.card := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact (card_filter_le _ _).trans directory_card

theorem mem_layer {j : ℕ} :
    (B,C) ∈ layer G U k (j+1) ↔ (B,C) ∈ directory G U k ∧
      ∃ D ∈ smallBags U k, D ⊆ B ∪ C ∧ (D ∩ C).Nonempty ∧
        allows G U B (D,D ∪ C) = true ∧ query G U k (layer G U k j) D (D ∪ C) = true := by
  rw [layer,mem_filter]

end HasseJump.Frontier.Detour.Leaf.Direction
