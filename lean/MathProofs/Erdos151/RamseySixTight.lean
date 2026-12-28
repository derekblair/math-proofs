import MathProofs.Erdos151.RamseySixSmallSplit
import MathProofs.Erdos151.RamseySixSmallStar
import MathProofs.Erdos151.RamseySixApartEnds
import MathProofs.Erdos151.RamseySixSingle
import MathProofs.Erdos151.RamseySixSizes
import MathProofs.Erdos151.RamseySixLone

/-! With six triples, two blocks of size three require ten fitting
doubles counted with multiplicity. So do a block of four and an
isolated edge. The remaining cases use the bounds for individual blocks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label} {x y : Point}

namespace Tight

private theorem no_edge_remainder (p : Tight A L) (k : K.card = 3)
    (four : 4 ≤ (fit L K).card) (rest : triples L \ block L K = {x,y})
    (e : A.Adj x y) : False := by
  have u : x ∈ triples L \ block L K := by rw [rest]; simp
  have v : y ∈ triples L \ block L K := by rw [rest]; simp
  have j := mem_triple.mp (mem_sdiff.mp u).1
  have a : x ∈ cls L (L x) := mem_cls.mpr rfl
  have b := opposite_class p.rows j a (mem_neighbors.mpr ⟨(mem_sdiff.mp v).1,e⟩)
  have cover : block L K ∪ block L (L x) = triples L := by
    refine Subset.antisymm (union_subset (block_sub k) (block_sub j)) ?_
    intro z m
    by_cases t : z ∈ block L K
    · exact mem_union_left _ t
    have n : z ∈ triples L \ block L K := mem_sdiff.mpr ⟨m,t⟩
    rw [rest] at n
    apply mem_union_right
    rcases mem_insert.mp n with h|h
    · rw [h]; exact self_block _ _
    rw [mem_singleton.mp h]
    exact mem_union_right _ b
  have first := (end_need p.toProfile k rest).1.trans (card_le_card (pool_sub p.toProfile a))
  have last := (end_need p.toProfile k (rest.trans (pair_comm _ _))).1.trans
    (card_le_card (pool_sub p.toProfile b))
  rw [other_other] at last
  have cap := p.grid_limit k j (outside_side k u) cover
  rw [pool_split L (L x)] at cap
  omega

private theorem no_four_block (p : Tight A L) (k : K.card = 3)
    (b : (block L K).card = 4) : False := by
  obtain ⟨four,left,right⟩ := p.size_four k b
  have n : (triples L \ block L K).card = 2 := by
    rw [card_sdiff_of_subset (block_sub k),p.six,b]
  obtain ⟨x,y,ne,rest⟩ := card_eq_two.mp n
  by_cases e : A.Adj x y
  · exact p.no_edge_remainder k four rest e
  rw [block_size] at b
  by_cases l : (cls L K).card = 3
  · exact p.toProfile.no_star k l (by omega) rest e
  by_cases r : (cls L (other K)).card = 3
  · exact p.toProfile.no_star (x := x) (y := y) (other_three k) r
      (by rw [other_other]; omega) (by rw [block_other,rest]) e
  exact p.no_isolates k (by omega) (by omega) rest ne e

private theorem no_small_blocks (p : Tight A L)
    (small : ∀ z ∈ triples L, (block L (L z)).card ≤ 3) : False := by
  obtain ⟨u,i,v,j,out,a,b⟩ := p.toProfile.small_split small
  have k := mem_triple.mp i
  have h := mem_triple.mp j
  have cover : block L (L u) ∪ block L (L v) = triples L := by
    apply eq_of_subset_of_card_le (union_subset (block_sub k) (block_sub h))
    rw [card_union_of_disjoint (block_disjoint out),a,b,p.six] <;> decide
  have := p.grid_limit k h (outside_side k (mem_sdiff.mpr ⟨j,out⟩)) cover
  have := p.size_three k a
  have := p.size_three h b
  omega

theorem impossible (p : Tight A L) : False := by
  by_cases small : ∀ z ∈ triples L, (block L (L z)).card ≤ 3
  · exact p.no_small_blocks small
  push Not at small
  obtain ⟨z,i,big⟩ := small
  have k := mem_triple.mp i
  have sub := block_sub (L := L) k
  have bound := (card_le_card sub).trans p.six.le
  by_cases four : (block L (L z)).card = 4
  · exact p.no_four_block k four
  by_cases five : (block L (L z)).card = 5
  · exact p.no_lone k five
  have six : (block L (L z)).card = 6 := by omega
  obtain ⟨left,right,lo,hi⟩ := p.size_six k six
  have cover := eq_of_subset_of_card_le sub (by rw [six,p.six] <;> decide)
  exact p.toProfile.single_impossible k cover left right lo hi

end Tight

end Erdos151.MarkSums.HighSix
