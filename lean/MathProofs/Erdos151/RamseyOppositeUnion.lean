import MathProofs.Erdos151.RamseyOppositeIsolated
import MathProofs.Erdos151.RamseyUnionSpare

/-! A double uses one of the ten available units even in the
union of two rows. At seven or more blanks, the restoration
bound then forbids four common entries of two short rows. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix

theorem double_count (p : Five A L) :
    (twice L).card + 44 = (∑ z, (L z).card) + (blank L).card := by
  have small (x) : (L x).card ≤ 3 := by
    have := p.rows.degree x
    have := p.floor x
    omega
  have none : (quads L).card = 0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro x i
    have t : (L x).card = 4 := (mem_filter.mp i).2
    have := small x
    omega
  have := exact_doubles p.rows
  have := count_triples small
  have := p.size
  omega

theorem union_price (p : Five A L) {a b : Fin 6} (U S : Finset Point) (disjoint : Disjoint U S)
    (eq : U = row L a ∪ row L b) (ten : U.card = 10) (few : mass A U ≤ 18)
    (floor : 186 ≤ mass A (univ \ U) + 2 * ∑ x ∈ univ \ U, (L x).card) :
    (blank L).card + (∑ x ∈ S, weight A L x) ≤ 6 + (S ∩ twice L).card := by
  have dis : Disjoint (univ \ U) U := sdiff_disjoint
  have whole := sdiff_union_of_subset (subset_univ U)
  have both := links_join (G := A) dis
  have left := links_split (G := A) (U := U) dis
  have labels := sum_sdiff (f := fun x => (L x).card) (subset_univ U)
  rw [whole,p.edges] at both
  rw [whole,links_self,links_flip A U (univ \ U)] at left
  have each (y : Point) (_ : y ∈ univ) :
      (if y ∈ S then weight A L y else 0) + (if y ∈ twice L then 1 else 0) +
        9*(if y ∈ U then 1 else 0) ≤ (if y ∈ S ∩ twice L then 1 else 0) +
      weight A L y + (if y ∈ U then (neighborsIn A univ y).card + (L y).card else 0) := by
    have := p.rows.degree y
    by_cases j : y ∈ S
    · have i : y ∉ U := fun m => disjoint_left.mp disjoint m j
      simp only [mem_inter,j,true_and,if_true,if_neg i]
      omega
    simp only [mem_inter,j,false_and,if_false]
    by_cases i : y ∈ U
    · have pos : 0 < (L y).card := by
        rcases mem_union.mp (eq.subset i) with u|u
        · exact card_pos.mpr ⟨a,(mem_filter.mp u).2⟩
        exact card_pos.mpr ⟨b,(mem_filter.mp u).2⟩
      have := p.floor y
      simp only [weight,loss,mem_two,mem_triple,if_pos i]
      split_ifs <;> omega
    simp only [weight,loss,mem_two,mem_triple,if_neg i]
    split_ifs <;> omega
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,← card_filter,
    sum_add_distrib,sum_add_distrib,← card_filter,← sum_filter,← sum_filter] at total
  simp only [filter_mem_eq_inter,univ_inter,ten,p.ten,sum_add_distrib] at total
  have := p.double_count
  unfold links at left both
  omega

set_option synthInstance.maxSize 2048 in
theorem common_three {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (p : Five r.graph L) (many : 7 ≤ (blank L).card)
    (a b : Fin 6) (ne : a ≠ b) (left : (row L a).card ≤ 7) (right : (row L b).card ≤ 7) :
    (row L a ∩ row L b).card ≤ 3 := by
  by_contra! high
  obtain ⟨ten,few,low⟩ := ten_cut ok r ne left right high
  have cost := p.union_price (a := a) (b := b) (row L a ∪ row L b) ∅ (by simp) rfl ten few low
  simp only [sum_empty,empty_inter,card_empty] at cost
  omega

end Erdos151.MarkSums.WalkDeficit.Five
