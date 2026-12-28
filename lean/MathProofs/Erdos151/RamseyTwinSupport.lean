import MathProofs.Erdos151.RamseyTwinCosts
import MathProofs.Erdos151.RamseyEdgeDoubles

/-! The common neighbors of two equally labeled triples can be
adjoined to any independent set of their exclusive neighbors.
The resulting labels use only the three opposite marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {u v : Point}

theorem TwinCut.cap (p : TwinCut A u v) (h : Rows A L)
    (t : u ∈ triples L) (same : L u = L v) :
    Thin A (exclusiveNeighbors A u v ∪ exclusiveNeighbors A v u) 4 := by
  let C := label A univ u v
  let S := exclusiveNeighbors A u v ∪ exclusiveNeighbors A v u
  refine ⟨(h.thin.restrict (subset_univ S)).tf,?_⟩
  intro I sub ind
  have sep : Disjoint I C := by
    apply disjoint_left.mpr
    intro z i j
    obtain ⟨_,a,b⟩ := mem_label.mp j
    rcases mem_union.mp (sub i) with k|k
    · exact (mem_dual.mp (mem_neighbors.mp k).1).2.2 b
    exact (mem_dual.mp (mem_neighbors.mp k).1).2.2 a
  have cross {y z} (i : y ∈ I) (j : z ∈ C) : ¬ A.Adj y z := by
    obtain ⟨_,a,b⟩ := mem_label.mp j
    rcases mem_union.mp (sub i) with k|k
    · exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) (mem_neighbors.mp k).2 a
    exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) (mem_neighbors.mp k).2 b
  have joint : Independent A (I ∪ C) := by
    intro y z i j e
    rcases mem_union.mp i with m|m <;> rcases mem_union.mp j with n|n
    · exact ind m n e
    · exact cross m n e
    · exact cross n m e.symm
    exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _)
      (mem_label.mp m).2.1 (mem_label.mp n).2.1 e
  have labels : (I ∪ C).biUnion L ⊆ other (L u) := by
    intro a j
    obtain ⟨z,i,k⟩ := mem_biUnion.mp j
    rcases mem_union.mp i with m|m
    · rcases mem_union.mp (sub m) with n|n
      · exact near_triple h (mem_neighbors.mp n).2 k
      rw [same]
      exact near_triple h (mem_neighbors.mp n).2 k
    exact near_triple h (mem_label.mp m).2.1 k
  have bound := h.marks _ joint
  rw [card_union_of_disjoint sep,show C.card = 2 from p.common] at bound
  have := card_le_card labels
  have := other_three (mem_triple.mp t)
  omega

theorem seven_six (h : Rows A L) (seven : (triples L).card = 7)
    (tight : mass A univ + (twice L).card = 258) (i : u ∈ triples L) :
    (neighborsIn A univ u).card = 6 := by
  have out : u ∉ twice L := by
    intro j
    have two : (L u).card = 2 := (mem_filter.mp j).2
    have := mem_triple.mp i
    omega
  have eq := seven_degree h seven tight u
  rw [if_pos i,if_neg out] at eq
  omega

end Erdos151.MarkSums.TripleBlocks
