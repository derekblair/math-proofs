import MathProofs.Erdos151.RamseyElevenCut
import MathProofs.Erdos151.RamseyMarkSlots

/-! The square supplies two entries in every row. On the leaf side
of the smaller block two marks have at most three private places
each, even after ignoring the exceptional double. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point}
variable {r s : Fin 6}

theorem MissedPair.balanced (p : MissedPair A L x a b)
    (same : ∀ d ∈ twice L, d ≠ x → L d = {r,s})
    (cross : ¬ OnSide {r,s} (L b)) : Square L (L b) := by
  have k := mem_triple.mp p.second.mem
  have right := p.second.deg.trans
    (card_le_card (opposite_class p.data.rows k (x := b) (mem_cls.mpr rfl)))
  obtain ⟨y,i⟩ := card_pos.mp (show 0 < (cls L (other (L b))).card by omega)
  have bound := p.square same cross y (mem_union_right _ i)
  have sub : neighborsIn A (block L (L b)) y ⊆ neighborsIn A (triples L) y :=
    filter_subset_filter _ (block_sub k)
  have left := bound.trans
    (card_le_card (sub.trans (opposite_class p.data.rows (other_three k) i)))
  rw [other_other] at left
  have size := p.four
  rw [block_size] at size
  exact ⟨k,by omega,by omega⟩

theorem MissedPair.leaf_cell (p : MissedPair A L x a b) (sq : Square L (L b)) :
    ∃ u v : Fin 6, u ≠ v ∧ u ∉ L a ∧ v ∉ L a ∧
      (group L u).card ≤ 3 ∧ (group L v).card ≤ 3 := by
  let H := other (L a)
  have k := mem_triple.mp p.first.mem
  have three : H.card = 3 := other_three k
  have leaves : 2 ≤ (cls L H).card := p.first.deg.trans
    (card_le_card (opposite_class p.data.rows k (x := a) (mem_cls.mpr rfl)))
  have split : H \ (H ∩ L b) = H ∩ other (L b) := by
    ext i
    simp only [mem_sdiff,mem_inter,mem_other]
    tauto
  have choose : ∃ J, Square L J ∧ block L J = block L (L b) ∧ 1 < (H ∩ J).card := by
    by_cases two : 1 < (H ∩ L b).card
    · exact ⟨L b,sq,rfl,two⟩
    have size := card_sdiff_add_card_eq_card (show H ∩ L b ⊆ H from inter_subset_left)
    rw [split] at size
    exact ⟨other (L b),sq.flip,block_other _ _,by omega⟩
  obtain ⟨J,t,eq,many⟩ := choose
  have small : (H ∪ J).card ≤ 4 := by
    have := card_union_add_card_inter H J
    have := t.three
    omega
  have dis : Disjoint (cls L H) (cls L J) := by
    apply disjoint_left.mpr
    intro z i j
    apply disjoint_left.mp p.sep (show z ∈ block L (L a) from mem_union_right _ i)
    rw [← eq]
    exact mem_union_left _ j
  let S := cls L H ∪ cls L J
  have labels (z) (m : z ∈ S) : L z = H ∨ L z = J := by
    rcases mem_union.mp m with i|i
    · exact .inl (mem_cls.mp i)
    exact .inr (mem_cls.mp i)
  have inside (z) (m : z ∈ S) : L z ⊆ H ∪ J := by
    rcases labels z m with e|e
    · rw [e]; exact subset_union_left
    rw [e]; exact subset_union_right
  have big (z) (m : z ∈ S) : 2 ≤ (L z).card := by
    rcases labels z m with e|e
    · rw [e,three]; decide
    rw [e,t.three]; decide
  have cap (i) (m : i ∈ H ∩ J) : (group L i).card ≤ 3 := by
    obtain ⟨h,j⟩ := mem_inter.mp m
    have full : S ⊆ S.filter fun z => i ∈ L z := by
      intro z n
      refine mem_filter.mpr ⟨n,?_⟩
      rcases labels z n with e|e
      · rw [e]; exact h
      rw [e]; exact j
    have bound := mark_slots p.data.rows inside big (mem_union_left J h)
    have used := card_le_card full
    change (cls L H ∪ cls L J).card ≤ _ at used
    rw [card_union_of_disjoint dis,t.left] at used
    omega
  obtain ⟨u,i,v,j,ne⟩ := one_lt_card.mp many
  exact ⟨u,v,ne,mem_other.mp (mem_inter.mp i).1,mem_other.mp (mem_inter.mp j).1,
    cap u i,cap v j⟩

end Erdos151.MarkSums.TripleBlocks
