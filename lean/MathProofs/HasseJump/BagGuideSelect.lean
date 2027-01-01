import MathProofs.HasseJump.BagGuideLayout
import MathProofs.HasseJump.BagSelectDisjoint

/-! # The recovered blocks in the selective count

The recovered tree gives pairwise disjoint blocks for the weighted count.
The separation inequality of Section 16.1 implies the weaker cut condition
used by the descent. Existence of an optimal decomposition satisfying the
separation inequality is separate.
-/

namespace HasseJump.Frontier.Detour
open Finset Select

variable {n : ℕ} {G : Fin n → Fin n → Bool} {t p b : ℕ} {C W X : Area n}

namespace Select

/-- Open sides of a separation, expressed using the crossing cover of a cut. -/
def OpenLinked (G : Fin n → Fin n → Bool) (W : Area n) :=
  ∀ D X, Guards G D X →
    ((W ∩ D) \ X).card ≤ (X \ W).card ∨ ((W \ D) \ X).card ≤ (X \ W).card

theorem fill_separator (sub : C ⊆ W) (low : (C \ X).card ≤ (X \ W).card) :
    C.card ≤ X.card := by
  have h : C ∩ X ⊆ X ∩ W := fun _ m =>
    mem_inter.mpr ⟨(mem_inter.mp m).2, sub (mem_inter.mp m).1⟩
  have := card_le_card h
  have c := card_sdiff_add_card_inter C X
  have x := card_sdiff_add_card_inter X W
  omega

theorem OpenLinked.linked (h : OpenLinked G W) : Linked G W := by
  intro D X g
  exact (h D X g).imp (fill_separator inter_subset_left) (fill_separator sdiff_subset)

end Select

namespace Guide

theorem Tree.block_subset {tr : Tree n} (m : C ∈ tr.blocks) : C ⊆ region tr := by
  induction tr with
  | leaf D => rw [show C = D from mem_singleton.mp m]; exact subset_rfl
  | fork l r il ir =>
    rcases mem_union.mp m with h | h
    · exact (il h).trans subset_union_left
    exact (ir h).trans subset_union_right

theorem Tree.Proper.apart {tr : Tree n} (h : tr.Proper G b p) : Select.Apart tr.blocks := by
  induction tr with
  | leaf C =>
    intro A ha B hb ne
    exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  | fork l r il ir =>
    obtain ⟨d, _, _, pl, pr⟩ := h
    intro A ha B hb ne
    rcases mem_union.mp ha with a | a <;> rcases mem_union.mp hb with c | c
    · exact il pl a c ne
    · exact Disjoint.mono (Tree.block_subset a) (Tree.block_subset c) d
    · exact Disjoint.mono (Tree.block_subset a) (Tree.block_subset c) d.symm
    exact ir pr a c ne

/-- One family serves the descent and every prefix count. -/
theorem Call.selection (sym : ∀ x y, G x y = G y x) (pos : 1 ≤ p)
    {c : Call t p G univ ∅} (conf : c.Confined) :
    ∃ L, Layout G (5*t+1) L univ ∧ Select.Apart L ∧ (∀ C ∈ L, C.card ≤ p) ∧
      (∀ W, OpenLinked G W → Near L (5*t+1) W) ∧
      ∀ k U, Patch.total G U (retained G k (nearBit L (5*t+1)) U) =
        Patch.total G U (retained G k (fun S => decide (Small (5*t+1) S)) U) +
          ∑ C ∈ L, Patch.total G U (retained G k (fun S => decide (Charged (5*t+1) C S)) U) := by
  obtain ⟨g, use, all, _⟩ := c.recover sym conf
  have built : ∃ L, Layout G (5*t+1) L univ ∧ Select.Apart L ∧ ∀ C ∈ L, C.card ≤ p := by
    rcases use.packs all pos with empty | ⟨tr, eq, proper⟩
    · refine ⟨{univ}, .leaf (mem_singleton_self _), ?_, ?_⟩
      · intro A ha B hb ne
        exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
      intro D hd
      rw [show D = univ from mem_singleton.mp hd, empty, card_empty]
      exact Nat.zero_le _
    exact ⟨tr.blocks, eq ▸ proper.select.1, proper.apart, proper.select.2⟩
  obtain ⟨L, layout, apart, size⟩ := built
  exact ⟨L, layout, apart, size, fun _ h => Select.Layout.near layout h.linked,
    fun k U => total_split apart G k U⟩

end Guide
end HasseJump.Frontier.Detour
