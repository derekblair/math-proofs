import MathProofs.Erdos151.RamseyRowUnion

/-! Equality in the degree budget fixes the cost of every nonempty
label. Apply the slope-nine restoration to any pair with a short
enough first deletion, retaining the internal edge count. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {r s : Fin 6}

theorem tight_entry (h : Rows A L)
    (tight : 306 ≤ mass A univ + (∑ z, (L z).card) + (blank L).card)
    {x : Point} (pos : 0 < (L x).card) :
    (neighborsIn A univ x).card + (L x).card = 9 := by
  have line (z : Point) (_ : z ∈ (univ : Finset Point)) :
      (neighborsIn A univ z).card + (L z).card + (if (L z).card = 0 then 1 else 0) ≤ 9 := by
    have := h.degree z
    have := h.thin.deg (mem_univ z)
    split <;> omega
  by_contra ne
  have := h.degree x
  have bound := sum_lt_sum line ⟨x,mem_univ _,by rw [if_neg (ne_of_gt pos)]; omega⟩
  rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at bound
  unfold mass blank at tight
  omega

theorem exact_row_cost (h : Rows A L)
    (tight : 306 ≤ mass A univ + (∑ z, (L z).card) + (blank L).card)
    (r s : Fin 6) :
    let U := row L r ∪ row L s
    mass A (univ \ U) + 2 * (∑ z ∈ univ \ U, (L z).card) + 18 * U.card =
      mass A univ + 2 * (∑ z, (L z).card) + mass A U := by
  let U := row L r ∪ row L s
  have each (z) (i : z ∈ U) : (neighborsIn A univ z).card + (L z).card = 9 := by
    apply tight_entry h tight
    rcases mem_union.mp i with m|m
    · exact card_pos.mpr ⟨r,(mem_filter.mp m).2⟩
    exact card_pos.mpr ⟨s,(mem_filter.mp m).2⟩
  have cost := sum_congr (s₁ := U) rfl each
  rw [sum_add_distrib,sum_const,smul_eq_mul] at cost
  change links A U univ + (∑ z ∈ U, (L z).card) = U.card * 9 at cost
  have dis : Disjoint (univ \ U) U := sdiff_disjoint
  have whole := sdiff_union_of_subset (subset_univ U)
  have both := links_join (G := A) dis
  have left := links_split (G := A) (U := U) dis
  have labels := sum_sdiff (f := fun z => (L z).card) (subset_univ U)
  rw [whole] at both
  rw [whole,links_self,links_flip A U (univ \ U)] at left
  change mass A (univ \ U) + 2 * (∑ z ∈ univ \ U, (L z).card) + 18 * U.card =
    mass A univ + 2 * (∑ z, (L z).card) + mass A U
  omega

set_option synthInstance.maxSize 2048 in
theorem short_restoration {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (g : ResidualGraph 118 134 X)
    (tight : 306 ≤ mass g.graph univ + (∑ z, (L z).card) + (blank L).card)
    (ne : r ≠ s) (short : (row L r).card ≤ 7) :
    364 ≤ mass g.graph univ + 2 * (∑ z, (L z).card) +
      mass g.graph (row L r ∪ row L s) := by
  have floor := ordered_floor (K := {r,s}) ok g ⟨s,r,ne.symm,pair_comm _ _,short⟩
  have n : (univ \ ({r,s} : Label)).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair_eq_two_iff.mpr ne]
  rw [rebuild_mass_inside,lifted,card_union_of_disjoint lifted_disjoint,
    card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ mark_injective,
    n,row_complement,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at floor
  have := card_le_card (subset_univ (row L r ∪ row L s))
  rw [card_univ,Fintype.card_fin] at this
  have cost := exact_row_cost (of_layer g ok) tight r s
  dsimp only at cost
  omega

end Erdos151.MarkSums.TripleBlocks
