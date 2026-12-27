import MathProofs.Erdos151.RamseyForkContacts

/-! At 127 edges four doubles use all four remaining units.
Charge the doubles outside each neighborhood before applying the
local deletion bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}


structure FourDoubles (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  size : (triples L).card = 7
  small : ∀ z, (L z).card ≤ 3
  four : (twice L).card = 4
  need : ∀ z, 1 + (L z).card ≤ 2*(neighborsIn A (triples L) z).card +
    (neighborsIn A (twice L) z).card

theorem four_doubles (h : Rows A L) (m : mass A univ = 254)
    (excess : (∑ v, (L v).card) + 2*(blank L).card + (once L).card = 75)
    (few : (blank L).card + (once L).card ≤ 23) : FourDoubles A L := by
  obtain ⟨size,small⟩ := seven_triples h (by omega) (by omega) excess
  have cost (S : Finset Point) (sub : S ⊆ twice L) : S.card ≤ ∑ z ∈ S, spare A L z := by
    have each (z) (i : z ∈ S) : 1 ≤ spare A L z := by
      have two : (L z).card = 2 := (mem_filter.mp (sub i)).2
      have := h.degree z
      rw [spare,if_neg (show z ∉ triples L from fun m => by have := mem_triple.mp m; omega)]
      omega
    simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum each
  have total := spare_total h
  have four : (twice L).card = 4 := by
    have := double_count L
    have := (cost _ (Subset.refl _)).trans
      (sum_le_sum_of_subset (f := spare A L) (subset_univ (twice L)))
    omega
  refine ⟨h,size,small,four,?_⟩
  intro z
  let D := twice L \ neighborsIn A (twice L) z
  have dis : Disjoint D (neighborsIn A univ z) := by
    apply disjoint_left.mpr
    intro w i j
    obtain ⟨u,v⟩ := mem_sdiff.mp i
    exact v (mem_neighbors.mpr ⟨u,(mem_neighbors.mp j).2⟩)
  have pay := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (D ∪ neighborsIn A univ z))
  rw [sum_union dis] at pay
  have eq : D.card + (neighborsIn A (twice L) z).card = (twice L).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := cost D sdiff_subset
  have := spare_row h m z
  omega

theorem FourDoubles.low (p : FourDoubles A L) (i : x ∈ triples L) :
    (neighborsIn A univ x).card ≤ 6 := by
  have := p.rows.degree x
  have := mem_triple.mp i
  omega

theorem FourDoubles.leaf (p : FourDoubles A L) (i : x ∈ triples L)
    (one : (neighborsIn A (triples L) x).card = 1) :
    2 ≤ (neighborsIn A (twice L) x).card := by
  have := p.need x
  have := mem_triple.mp i
  omega

end Erdos151.MarkSums.TripleBlocks
