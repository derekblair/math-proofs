import MathProofs.HasseJump.BagSelectDecision

/-! # Concentration at one leaf of a binary layout

A cut charges the full graph, even if the search is processing a
prefix. The vertices paying for crossing edges may be on either side.
The induction only needs a cover by the two children at a fork.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {b : ℕ}
  {L : Finset (Area n)} {D W : Area n}

def Guards (G : Fin n → Fin n → Bool) (D X : Area n) :=
  ∀ u ∈ D, ∀ v ∉ D, G u v = true → u ∈ X ∨ v ∈ X

def Thin (G : Fin n → Fin n → Bool) (b : ℕ) (D : Area n) :=
  ∃ X, Guards G D X ∧ X.card ≤ b

def Linked (G : Fin n → Fin n → Bool) (W : Area n) :=
  ∀ D X, Guards G D X → (W ∩ D).card ≤ X.card ∨ (W \ D).card ≤ X.card

theorem linked_empty (G : Fin n → Fin n → Bool) : Linked G ∅ := by
  intro D X _
  exact .inl (by simp)

theorem linked_down (G : Fin n → Fin n → Bool) : Hereditary (Linked G) := by
  intro A B sub good D X cut
  rcases good D X cut with low | low
  · exact .inl ((card_le_card (show A ∩ D ⊆ B ∩ D from
      fun _ m => mem_inter.mpr ⟨sub (mem_inter.mp m).1,(mem_inter.mp m).2⟩)).trans low)
  exact .inr ((card_le_card (show A \ D ⊆ B \ D from
    fun _ m => mem_sdiff.mpr ⟨sub (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)).trans low)

theorem Linked.cross (good : Linked G W) (cut : Thin G b D) (many : b < (W ∩ D).card) :
    (W \ D).card ≤ b := by
  obtain ⟨X,g,small⟩ := cut
  exact ((good D X g).resolve_left (not_le.mpr (small.trans_lt many))).trans small

inductive Layout (G : Fin n → Fin n → Bool) (b : ℕ) (L : Finset (Area n)) :
    Area n → Prop
  | leaf {C} : C ∈ L → Layout G b L C
  | fork {A B} : Thin G b A → Thin G b B →
      Layout G b L A → Layout G b L B → Layout G b L (A ∪ B)

def Near (L : Finset (Area n)) (b : ℕ) (W : Area n) :=
  W.card ≤ 3*b ∨ ∃ C ∈ L, (W \ C).card ≤ b

theorem Layout.descend (tree : Layout G b L D) (good : Linked G W)
    (big : 3*b < W.card) (outside : (W \ D).card ≤ b) :
    ∃ C ∈ L, (W \ C).card ≤ b := by
  induction tree with
  | leaf m => exact ⟨_,m,outside⟩
  | @fork A B a c _ _ left right =>
    by_cases hit : b < (W ∩ A).card
    · exact left (good.cross a hit)
    apply right
    apply good.cross c
    have sub : W ⊆ (W \ (A ∪ B)) ∪ ((W ∩ A) ∪ (W ∩ B)) := by
      intro x hx
      by_cases m : x ∈ A ∪ B
      · apply mem_union_right
        rcases mem_union.mp m with u | v
        · exact mem_union_left _ (mem_inter.mpr ⟨hx,u⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨hx,v⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,m⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    have both := card_union_le (W ∩ A) (W ∩ B)
    omega

theorem Layout.near (tree : Layout G b L univ) (good : Linked G W) : Near L b W := by
  by_cases low : W.card ≤ 3*b
  · exact .inl low
  exact .inr (tree.descend good (lt_of_not_ge low) (by rw [show W \ univ = ∅ from by ext x; simp]; simp))

end HasseJump.Frontier.Detour.Select
