import MathProofs.Erdos151.RamseyTripleNeighbors

/-! At 127 edges and eight units of excess, reserve two missing degrees
per triple. Only two more are available, even across both neighborhoods
of an edge. In particular an edge cannot be isolated among the triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

def spare (A : SimpleGraph Point) (L : Point → Label) (y : Point) :=
  8 - ((neighborsIn A univ y).card + 2 * (if y ∈ triples L then 1 else 0))

private theorem account (h : Rows A L) (y : Point) :
    (neighborsIn A univ y).card + 2 * (if y ∈ triples L then 1 else 0) + spare A L y = 8 := by
  have := h.thin.deg (mem_univ y)
  have := h.degree y
  simp only [spare,mem_triple]
  split_ifs <;> omega

theorem spare_total (h : Rows A L) :
    mass A univ + 2*(triples L).card + (∑ y, spare A L y) = 272 := by
  have total := sum_congr (s₁ := univ) rfl fun y _ => account h y
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  exact total

theorem spare_line (h : Rows A L) (x : Point) :
    256 + 2*(L x).card ≤ mass A univ + 4*(neighborsIn A (triples L) x).card +
      2 * ∑ y ∈ neighborsIn A univ x, spare A L y := by
  have total := sum_congr (s₁ := neighborsIn A univ x) rfl fun y _ => account h y
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,neighbor_sum,sum_const,smul_eq_mul] at total
  have line := deficit_line h.thin x
  unfold rowsum at line
  have := h.degree x
  omega

theorem spare_row (h : Rows A L) (m : mass A univ = 254) (x : Point) :
    1 + (L x).card ≤ 2*(neighborsIn A (triples L) x).card +
      ∑ y ∈ neighborsIn A univ x, spare A L y := by
  have := spare_line h x
  omega

structure Paired (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  size : (triples L).card = 8
  small : ∀ x, (L x).card ≤ 3
  hit : ∀ x, 2 ≤ (L x).card → (neighborsIn A (triples L) x).Nonempty
  edge : ∀ x ∈ triples L, ∀ y ∈ triples L, A.Adj x y →
    3 ≤ (neighborsIn A (triples L) x).card + (neighborsIn A (triples L) y).card

theorem paired127 (h : Rows A L) (m : mass A univ = 254)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 76) :
    Paired A L := by
  have bound := quad_charge h (by omega)
  rw [m] at bound
  have small (x) : (L x).card ≤ 3 := by
    by_contra! many
    have := min_five h.thin x
    have := h.degree x
    have := card_pos.mpr (show (quads L).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    omega
  have size : (triples L).card = 8 := by have := count_triples small; omega
  have budget (S : Finset Point) : (∑ y ∈ S, spare A L y) ≤ 2 := by
    have := sum_le_sum_of_subset (f := spare A L) (subset_univ S)
    have := spare_total h
    omega
  refine ⟨h,size,small,?_,?_⟩
  · intro x big
    have := spare_row h m x
    have := budget (neighborsIn A univ x)
    exact card_pos.mp (by omega)
  intro x i y j e
  have sep : Disjoint (neighborsIn A univ x) (neighborsIn A univ y) := by
    apply disjoint_left.mpr
    intro z a b
    exact h.thin.tf (mem_univ x) (mem_univ y) (mem_univ z) e
      (mem_neighbors.mp a).2 (mem_neighbors.mp b).2
  have cost := budget (neighborsIn A univ x ∪ neighborsIn A univ y)
  rw [sum_union sep] at cost
  have := spare_row h m x
  have := spare_row h m y
  have := mem_triple.mp i
  have := mem_triple.mp j
  omega

end Erdos151.MarkSums.TripleBlocks
