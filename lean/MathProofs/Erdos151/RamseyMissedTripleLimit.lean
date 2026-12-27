import MathProofs.Erdos151.RamseyMissedSides
import MathProofs.Erdos151.RamseyMissedDoubleLimit

/-! The two large blocks outside a missed triple use all six
remaining places. Every double has a neighbor there, so deleting
the one exception brings the total down to at most 44. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem Seven127.triple_limit (p : Seven127 A L) (many : 2 ≤ (twice L).card)
    (high : 23 ≤ (once L).card) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) : (∑ z, (L z).card) ≤ 47 := by
  by_contra! large
  have k := mem_triple.mp i
  have side (z) (low : (L z).card ≤ 2) : OnSide (L z) (L x) := by
    by_cases one : (L z).card ≤ 1
    · exact side_small _ one
    exact .inr (near_triple p.rows (p.second (y := z) i miss (by omega)).1)
  have more (y) (j : y ∈ triples L) :
      ∃ z ∈ triples L, z ∉ block L (L x) ∪ block L (L y) := by
    by_contra! inside
    have cover : SideCover L (L x) (L y) := by
      intro z
      by_cases low : (L z).card ≤ 2
      · exact .inl (side z low)
      have t : z ∈ triples L := mem_triple.mpr (by have := p.small z; omega)
      exact (mem_union.mp (inside z t)).imp side_of_block side_of_block
    have := cover.bound p.rows k (mem_triple.mp j)
    omega
  obtain ⟨a,u,out⟩ := more x i
  obtain ⟨b,v,apart⟩ := more a u
  have left : a ∉ block L (L x) := fun m => out (mem_union_left _ m)
  have right : b ∉ block L (L x) := fun m => apart (mem_union_left _ m)
  have diff : b ∉ block L (L a) := fun m => apart (mem_union_right _ m)
  let B := block L (L a) ∪ block L (L b)
  have sub : B ⊆ triples L := union_subset (block_sub (mem_triple.mp u)) (block_sub (mem_triple.mp v))
  have free : x ∉ B := by
    intro m
    rcases mem_union.mp m with l|r
    · exact disjoint_left.mp (block_disjoint left) (self_block _ _) l
    exact disjoint_left.mp (block_disjoint right) (self_block _ _) r
  have six : 6 ≤ B.card := by
    unfold B
    rw [card_union_of_disjoint (block_disjoint diff)]
    have := p.outside_size many high i miss u left
    have := p.outside_size many high i miss v right
    omega
  have full : insert x B = triples L := eq_of_subset_of_card_le (insert_subset i sub)
    (by rw [card_insert_of_notMem free,p.size]; omega)
  have rest (z) (t : z ∈ triples L) (ne : z ≠ x) : z ∈ B := by
    rw [← full] at t
    exact (mem_insert.mp t).resolve_left ne
  have cover (z) (m : z ∈ univ \ {x}) : OnSide (L z) (L a) ∨ OnSide (L z) (L b) := by
    by_cases one : (L z).card ≤ 1
    · exact .inl (side_small _ one)
    by_cases two : (L z).card = 2
    · have both := (p.second i miss two).2
      obtain ⟨w,j,outside⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x} : Finset Point).card < (neighborsIn A (triples L) z).card by
          rw [card_singleton]; omega)
      obtain ⟨t,e⟩ := mem_neighbors.mp j
      exact (mem_union.mp (rest w t (fun eq => outside (mem_singleton.mpr eq)))).imp
        (side_opposite p.rows e) (side_opposite p.rows e)
    have t : z ∈ triples L := mem_triple.mpr (by have := p.small z; omega)
    exact (mem_union.mp (rest z t (fun eq => (mem_sdiff.mp m).2 (mem_singleton.mpr eq)))).imp
      side_of_block side_of_block
  have bound := two_partitions_on p.rows cover (mem_triple.mp u) (mem_triple.mp v)
  have sum := sum_sdiff (f := fun z => (L z).card) (subset_univ {x})
  rw [sum_singleton] at sum
  omega

end Erdos151.MarkSums.TripleBlocks
