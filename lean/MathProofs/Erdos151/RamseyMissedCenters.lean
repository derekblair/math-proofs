import MathProofs.Erdos151.RamseyMissCenters

/-! At 127 edges a triple missed by all seven triples meets every
double. With at least three doubles each of the other two blocks
has a center whose label contains one of these pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point}

structure MissedCenters (A : SimpleGraph Point) (L : Point → Label) (x a b : Point) : Prop where
  seven : Seven127 A L
  many : 3 ≤ (twice L).card
  triple : x ∈ triples L
  miss : ¬ (neighborsIn A (triples L) x).Nonempty
  left : Center A L a
  right : Center A L b
  diff : b ∉ block L (L a)
  cover : ∀ z ≠ x, OnSide (L z) (L a) ∨ OnSide (L z) (L b)

namespace MissedCenters

theorem swap (p : MissedCenters A L x a b) : MissedCenters A L x b a :=
  ⟨p.seven,p.many,p.triple,p.miss,p.right,p.left,
   fun u => disjoint_left.mp (block_disjoint p.diff) (self_block _ _) u,
   fun z ne => (p.cover z ne).symm⟩

theorem size (p : MissedCenters A L x a b) (high : 47 ≤ ∑ z, (L z).card) :
    (block L (L a)).card = 3 := by
  have k := mem_triple.mp p.left.mem
  have j := mem_triple.mp p.right.mem
  have out : x ∉ block L (L a) ∪ block L (L b) := by
    intro i
    have full : SideCover L (L a) (L b) := by
      intro z
      by_cases eq : z = x
      · subst z
        exact (mem_union.mp i).imp side_of_block side_of_block
      exact p.cover z eq
    have := full.bound p.seven.rows k j
    omega
  have sub := union_subset (block_sub (L := L) k) (block_sub j)
  have count := card_le_card (insert_subset p.triple sub)
  rw [card_insert_of_notMem out,card_union_of_disjoint (block_disjoint p.diff),
    p.seven.size] at count
  have := block_degree p.seven.rows p.left.mem
  have := block_degree p.seven.rows p.right.mem
  have := p.left.deg
  have := p.right.deg
  omega

theorem one (p : MissedCenters A L x a b) (high : 47 ≤ ∑ z, (L z).card) :
    (cls L (L a)).card = 1 := by
  have own : a ∈ cls L (L a) := mem_cls.mpr rfl
  have := card_pos.mpr (show (cls L (L a)).Nonempty from ⟨a,own⟩)
  have := card_le_card (opposite_class p.seven.rows (mem_triple.mp p.left.mem) own)
  have := p.left.deg
  have := p.size high
  have := block_size L (L a)
  omega

theorem pair (p : MissedCenters A L x a b) (high : 47 ≤ ∑ z, (L z).card) :
    ∃ d, (L d).card = 2 ∧ L d ⊆ L a ∧ L d ⊆ other (L x) := by
  have h := p.seven.rows
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) a).card from
    lt_of_lt_of_le (show 0 < 2 by decide) p.left.deg)
  obtain ⟨i,e⟩ := mem_neighbors.mp m
  have opp := opposite_class h (mem_triple.mp p.left.mem) (x := a) (mem_cls.mpr rfl) m
  have sub := opposite_class h (other_three (mem_triple.mp p.left.mem)) opp
  rw [other_other] at sub
  have n : (neighborsIn A (triples L) v).card = 1 := by
    have := card_pos.mpr (show (neighborsIn A (triples L) v).Nonempty from
      ⟨a,mem_neighbors.mpr ⟨p.left.mem,e.symm⟩⟩)
    have := card_le_card sub
    have := p.one high
    omega
  obtain ⟨d,j,hit⟩ := p.seven.leaf_double p.many i n
  have two : (L d).card = 2 := (mem_filter.mp j).2
  have inc := near_triple h hit
  rw [mem_cls.mp opp,other_other] at inc
  exact ⟨d,two,inc,near_triple h (p.seven.second p.triple p.miss two).1⟩

end MissedCenters
end Erdos151.MarkSums.TripleBlocks
