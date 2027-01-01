import MathProofs.Erdos151.RamseyFive127Gain
import MathProofs.Erdos151.RamseyTripleSpare
import MathProofs.Erdos151.RamseyShortWeight

/-! In the light case each marked five needs four spare units.
Quads keep their own three units outside all these neighborhoods. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five127
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem need (h : Rows A L) (m : mass A univ = 254)
    (t : (blank L).card = 5) (p : (once L).card = 23) (light : blankLoad A L < 6)
    (x : Point) (i : x ∈ markedFives A L) :
    4 ≤ ∑ z ∈ neighborsIn A univ x, spare A L z := by
  obtain ⟨five,big⟩ := (mem_filter.mp i).2
  have one : (neighborsIn A (triples L) x).card ≤ 1 := by
    by_cases eq : (L x).card = 3
    · exact light_degree h (by omega) (by omega) light x (mem_triple.mpr eq)
    have := h.degree x
    have quad : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,by omega⟩
    apply card_le_one_iff.mpr
    intro y z a _
    have := mem_triple.mp (mem_neighbors.mp a).1
    have := quad_neighbor h quad (y := y) (mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp a).2⟩)
    omega
  have each (z) (_ : z ∈ neighborsIn A univ x) :
      8 ≤ (neighborsIn A univ z).card + 2*(if z ∈ triples L then 1 else 0) + spare A L z := by
    unfold spare
    omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,five,sum_add_distrib,sum_add_distrib,← mul_sum,neighbor_sum] at total
  have cap := (SixPairs.distant_five h.thin five).2
  unfold rowsum at cap
  omega

theorem light_fives (h : Rows A L) (m : mass A univ = 254)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ x, (L x).card) = 41)
    (light : blankLoad A L < 6) : (markedFives A L).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y i j
  by_contra ne
  have dis : Disjoint (neighborsIn A univ x) (neighborsIn A univ y) := by
    apply disjoint_left.mpr
    intro z a b
    have pos : 0 < (label A univ x y).card := card_pos.mpr
      ⟨z,mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp a).2,(mem_neighbors.mp b).2⟩⟩
    have := LowPairs.common h.thin ne (mem_filter.mp i).2.1.le (mem_filter.mp j).2.1.le
      (by decide)
    omega
  have away (v) (k : v ∈ markedFives A L) : Disjoint (neighborsIn A univ v) (quads L) := by
    apply disjoint_left.mpr
    intro z a b
    have := (mem_filter.mp k).2.2
    have := quad_neighbor h b (y := v) (mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp a).2.symm⟩)
    omega
  have cost (z) (a : z ∈ quads L) : spare A L z = 3 := by
    have four : (L z).card = 4 := (mem_filter.mp a).2
    simp [spare,quad_degree h a,mem_triple,four]
  have cap := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (neighborsIn A univ x ∪ neighborsIn A univ y ∪ quads L))
  rw [sum_union (disjoint_union_left.mpr ⟨away x i,away y j⟩),sum_union dis,
    sum_congr rfl cost,sum_const,smul_eq_mul] at cap
  obtain ⟨few,size⟩ := counts h m t p s
  have := spare_total h
  have := need h m t p light x i
  have := need h m t p light y j
  omega

end Erdos151.MarkSums.Five127
