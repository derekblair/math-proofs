import MathProofs.Erdos151.RamseyForkFull
import MathProofs.Erdos151.RamseyMissCenters

/-! Two distinct pairs avoiding a missed triple overlap and cover
its complementary label. A second missed triple or an isolated
edge can therefore occur only in the original block. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem Seven127.same_block (p : Seven127 A L) (many : 2 ≤ (twice L).card)
    (high : 23 ≤ (once L).card) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (j : y ∈ triples L)
    (side : ∀ z ∈ twice L, OnSide (L z) (L y)) : y ∈ block L (L x) := by
  obtain ⟨d,u,f,v,ne⟩ := one_lt_card.mp (show 1 < (twice L).card by omega)
  have two : (L d).card = 2 := (mem_filter.mp u).2
  have pair : (L f).card = 2 := (mem_filter.mp v).2
  have k := other_three (mem_triple.mp i)
  have sub := union_subset (near_triple p.rows (p.second i miss two).1)
    (near_triple p.rows (p.second i miss pair).1)
  have size := card_le_card sub
  have eq : L d ∪ L f = other (L x) := by
    apply eq_of_subset_of_card_le sub
    by_contra! small
    have left := eq_of_subset_of_card_le (show L d ⊆ L d ∪ L f from fun _ m => mem_union_left _ m)
      (by omega)
    have right := eq_of_subset_of_card_le (show L f ⊆ L d ∪ L f from fun _ m => mem_union_right _ m)
      (by omega)
    exact distinct_pairs p.rows high u v ne (left.trans right.symm)
  have overlap := card_union_add_card_inter (L d) (L f)
  obtain ⟨r,m⟩ := card_pos.mp (show 0 < (L d ∩ L f).card by omega)
  obtain ⟨a,b⟩ := mem_inter.mp m
  have fits : OnSide (other (L x)) (L y) := by
    rw [← eq]
    rcases side d u with l|l <;> rcases side f v with r|r
    · exact .inl (union_subset l r)
    · exact (mem_other.mp (r b) (l a)).elim
    · exact (mem_other.mp (l a) (r b)).elim
    exact .inr (union_subset l r)
  apply mem_block.mpr
  rcases fits with l|l
  · exact .inr (eq_of_subset_of_card_le l (by have := mem_triple.mp j; omega)).symm
  have same := eq_of_subset_of_card_le l (by have := other_three (mem_triple.mp j); omega)
  exact .inl (by simpa only [other_other] using congrArg other same.symm)

theorem Seven127.outside_size (p : Seven127 A L) (many : 2 ≤ (twice L).card)
    (high : 23 ≤ (once L).card) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (j : y ∈ triples L)
    (out : y ∉ block L (L x)) : 3 ≤ (block L (L y)).card := by
  by_contra! small
  apply out
  apply p.same_block many high i miss j
  intro z v
  have two : (L z).card = 2 := (mem_filter.mp v).2
  by_cases hit : (neighborsIn A (triples L) y).Nonempty
  · obtain ⟨w,m⟩ := hit
    obtain ⟨t,e⟩ := mem_neighbors.mp m
    have opp := opposite_class p.rows (mem_triple.mp j) (x := y) (mem_cls.mpr rfl) m
    have back : y ∈ neighborsIn A (triples L) w := mem_neighbors.mpr ⟨j,e.symm⟩
    have eq : block L (L w) = block L (L y) := by rw [mem_cls.mp opp,block_other]
    have a := block_degree p.rows j
    have b := block_degree p.rows t
    rw [eq] at b
    have := card_pos.mpr (show (neighborsIn A (triples L) y).Nonempty from ⟨w,m⟩)
    have := card_pos.mpr (show (neighborsIn A (triples L) w).Nonempty from ⟨y,back⟩)
    rcases p.edge_hit (double_spare p.rows two) j t e (by omega) (by omega) with l|l
    · exact side_opposite p.rows l.symm (self_block _ _)
    exact side_opposite p.rows l.symm (mem_union_right _ opp)
  exact .inr (near_triple p.rows (p.second j hit two).1)

end Erdos151.MarkSums.TripleBlocks
