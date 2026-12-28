import MathProofs.Erdos151.RamseyLowNeighbors
import MathProofs.Erdos151.RamseyTripleSpare

/-! At 129 edges at least three vertices of degree below eight
miss both open neighborhoods along any edge incident to a five. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five129
open Frozen Low127 SixPairs TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem requirements (h : Thin A univ 8) (m : mass A univ = 258)
    (dx : (neighborsIn A univ x).card = 5) :
    2 ≤ (side A x).card ∧ 3 ≤ (distant A univ x).card ∧
      4 ≤ ∑ v ∈ neighborsIn A univ x, debt A v := by
  obtain ⟨need,cap⟩ := distant_five h dx
  have limit := h.private_total (mem_univ x)
  rw [dx] at limit
  have total := balance h (neighborsIn A univ x)
  rw [dx] at total
  have each (z) (_ : z ∈ neighborsIn A univ x) :
      debt A z ≤ 3 * (if z ∈ low A then 1 else 0) := by
    have := min_five h z
    simp only [debt,low,mem_filter,mem_univ,true_and]
    split <;> omega
  have bound := sum_le_sum each
  have eq : (neighborsIn A univ x).filter (· ∈ low A) = side A x := by
    ext z
    simp only [side,mem_filter,mem_neighbors,mem_univ,true_and,and_comm]
  rw [← mul_sum,← card_filter,eq] at bound
  unfold rowsum at cap need
  omega

theorem apart_count (h : Thin A univ 8) (m : mass A univ = 258)
    (dx : (neighborsIn A univ x).card = 5) (edge : A.Adj x y) :
    5 + (side A y).card ≤ (low A).card := by
  have dis : Disjoint (side A x) (side A y) := disjoint_left.mpr fun z i j =>
    h.tf (mem_univ x) (mem_univ y) (mem_univ z) edge
      (mem_neighbors.mp i).2 (mem_neighbors.mp j).2
  have sub : side A x ∪ side A y ⊆ low A := union_subset (filter_subset _ _) (filter_subset _ _)
  have inc : distant A univ x ⊆ low A \ (side A x ∪ side A y) := by
    intro v i
    have lo : v ∈ low A := mem_filter.mpr ⟨mem_univ _,by have := distant_degree h i; omega⟩
    refine mem_sdiff.mpr ⟨lo,fun j => ?_⟩
    rcases mem_union.mp j with a|b
    · exact (mem_dual.mp (mem_filter.mp i).1).2.2 (mem_neighbors.mp a).2
    exact distant_apart i y edge (mem_neighbors.mp b).2.symm
  have bound := card_le_card inc
  rw [card_sdiff_of_subset sub,card_union_of_disjoint dis] at bound
  obtain ⟨a,b,_⟩ := requirements h m dx
  omega

theorem spare_need (h : Rows A L) (m : mass A univ = 258)
    (dx : (neighborsIn A univ x).card = 5) (one : (neighborsIn A (triples L) x).card ≤ 1) :
    2 ≤ ∑ z ∈ neighborsIn A univ x, spare A L z := by
  have line (z) (_ : z ∈ neighborsIn A univ x) :
      debt A z ≤ 2 * (if z ∈ triples L then 1 else 0) + spare A L z := by
    unfold spare debt
    omega
  have cap := sum_le_sum line
  rw [sum_add_distrib,← mul_sum,neighbor_sum] at cap
  have := (requirements h.thin m dx).2.2
  omega

end Erdos151.MarkSums.Five129
