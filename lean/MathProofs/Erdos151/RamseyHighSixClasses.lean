import MathProofs.Erdos151.RamseyHighSixRows

/-! Count the different doubles available on one side of a block.
Two triples seeing the same two opposite copies cannot share any double. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full

def pool (L : Point → Label) (K : Label) := (twice L).filter fun z => L z ⊆ K

theorem pool_split (L : Point → Label) (K : Label) :
    (fit L K).card = (pool L K).card + (pool L (other K)).card := by
  have eq : fit L K = pool L K ∪ pool L (other K) := by
    ext z
    simp only [fit,pool,mem_filter,OnSide,mem_union,and_or_left]
  rw [eq]
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro z i j
  obtain ⟨a,u⟩ := card_pos.mp (show 0 < (L z).card by rw [mem_two.mp (mem_filter.mp i).1]; decide)
  exact mem_other.mp ((mem_filter.mp j).2 u) ((mem_filter.mp i).2 u)

theorem pool_sub (p : Full A L) (i : x ∈ cls L K) :
    neighborsIn A (twice L) x ⊆ pool L (other K) := by
  intro z m
  exact mem_filter.mpr ⟨(mem_neighbors.mp m).1,by
    rw [← mem_cls.mp i]
    exact near_triple p.rows (mem_neighbors.mp m).2⟩

theorem joint (p : Full A L) (i : x ∈ triples L) (j : y ∈ triples L) (ne : x ≠ y) :
    (neighborsIn A (triples L) x ∩ neighborsIn A (triples L) y).card +
    (neighborsIn A (twice L) x ∩ neighborsIn A (twice L) y).card ≤ 2 := by
  let C := fun S => neighborsIn A S x ∩ neighborsIn A S y
  have sub (S) : C S ⊆ label A univ x y := fun v m =>
    mem_label.mpr ⟨mem_univ v,(mem_neighbors.mp (mem_inter.mp m).1).2,
      (mem_neighbors.mp (mem_inter.mp m).2).2⟩
  have sep : Disjoint (C (triples L)) (C (twice L)) := by
    apply disjoint_left.mpr
    intro z a b
    have := mem_triple.mp (mem_neighbors.mp (mem_inter.mp a).1).1
    have := mem_two.mp (mem_neighbors.mp (mem_inter.mp b).1).1
    omega
  have bound := card_le_card (union_subset (sub (triples L)) (sub (twice L)))
  rw [card_union_of_disjoint sep] at bound
  exact bound.trans (by have := LowPairs.common p.rows.thin ne (p.toProfile.low i) (p.toProfile.low j) (by decide); omega)

theorem pair_need (p : Full A L) (k : K.card = 3) (two : 2 ≤ (cls L K).card) :
    6 ≤ 2*(cls L (other K)).card + (pool L (other K)).card := by
  obtain ⟨x,i,y,j,ne⟩ := one_lt_card.mp (show 1 < (cls L K).card by omega)
  have a : x ∈ triples L := block_sub k (mem_union_left _ i)
  have b : y ∈ triples L := block_sub k (mem_union_left _ j)
  have := p.joint a b ne
  have := p.toProfile.demand a
  have := p.toProfile.demand b
  have := card_le_card (union_subset (opposite_class p.rows k i) (opposite_class p.rows k j))
  have := card_le_card (union_subset (p.pool_sub i) (p.pool_sub j))
  have := card_union_add_card_inter (neighborsIn A (triples L) x) (neighborsIn A (triples L) y)
  have := card_union_add_card_inter (neighborsIn A (twice L) x) (neighborsIn A (twice L) y)
  omega

theorem two_against_three (p : Full A L) (k : K.card = 3) (two : 2 ≤ (cls L K).card)
    (three : (cls L (other K)).card = 3) : 1 ≤ (pool L (other K)).card := by
  obtain ⟨x,i,y,j,ne⟩ := one_lt_card.mp (show 1 < (cls L K).card by omega)
  have a : x ∈ triples L := block_sub k (mem_union_left _ i)
  have b : y ∈ triples L := block_sub k (mem_union_left _ j)
  have := p.joint a b ne
  have := p.toProfile.demand a
  have := p.toProfile.demand b
  have := card_le_card (p.pool_sub i)
  have := card_le_card (p.pool_sub j)
  have := card_le_card (union_subset (opposite_class p.rows k i) (opposite_class p.rows k j))
  have := card_union_add_card_inter (neighborsIn A (triples L) x) (neighborsIn A (triples L) y)
  omega

end Full

end Erdos151.MarkSums.HighSix
