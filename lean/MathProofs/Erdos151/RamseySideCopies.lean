import MathProofs.Erdos151.RamseyShortBlocks
import MathProofs.Erdos151.RamseyRepeatCharge

/-! A repeated triple leaves cap four on the blanks and private
vertices of its side that the two copies miss. Count even the
private vertices on the other side, allowing twelve places there. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

theorem side_entries (h : Rows A L) (k : K.card = 3) :
    (blank L).card + (once L).card ≤ (∑ x, entryCost (L x) K) + 12 := by
  let P := (other K).biUnion (group L)
  have high : P.card ≤ 12 := by
    have dis : (↑(other K) : Set (Fin 6)).PairwiseDisjoint (group L) :=
      fun _ _ _ _ ne => groups_disjoint ne
    have := private_bound h (other K)
    rw [other_three k] at this
    unfold P
    rw [card_biUnion dis]
    exact this
  have each (x : Point) (_ : x ∈ univ) :
      zeroWt (L x).card + (if x ∈ once L then 1 else 0) ≤
        entryCost (L x) K + if x ∈ P then 1 else 0 := by
    by_cases one : x ∈ once L
    · obtain ⟨a,eq⟩ := card_eq_one.mp (mem_once.mp one)
      have size := mem_once.mp one
      rw [if_pos one,show zeroWt (L x).card = 0 by simp [zeroWt,size]]
      by_cases hit : a ∈ K
      · have sub : L x ⊆ K := by rw [eq]; exact singleton_subset_iff.mpr hit
        rw [entryCost,if_pos (show (L x).card ≤ 2 ∧ L x ⊆ K from ⟨by omega,sub⟩)]
        omega
      have i : x ∈ P := mem_biUnion.mpr ⟨a,mem_other.mpr hit,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
      rw [if_pos i]
      omega
    rw [if_neg one,zeroWt]
    by_cases zero : (L x).card = 0
    · have sub : L x ⊆ K := by rw [card_eq_zero.mp zero]; exact empty_subset _
      rw [if_pos zero,entryCost,if_pos (show (L x).card ≤ 2 ∧ L x ⊆ K from ⟨by omega,sub⟩)]
      omega
    rw [if_neg zero]
    exact Nat.zero_le _
  have total := sum_le_sum each
  simp only [sum_add_distrib,empty_weight,← card_filter,filter_mem_eq_inter,univ_inter] at total
  omega

theorem copy_load (h : Rows A L) (many : 16 ≤ (once L).card)
    (k : K.card = 3) (pos : 1 ≤ (cls L K).card) :
    (blank L).card + (once L).card + 4*(cls L K).card ≤
      33 + links A (blank L) (triples L) := by
  have cost := side_charge h k ⟨pos,class_four h k many⟩
  have mono := links_mono (G := A) (U := blank L)
    (show cls L K ⊆ triples L from fun _ i => (block_sub k) (mem_union_left _ i))
  rw [links_flip A (cls L K),links_flip A (triples L)] at mono
  have := side_entries h k
  omega

theorem triple_load (A : SimpleGraph Point) (L : Point → Label) :
    2 * links A (blank L) (triples L) ≤ blankLoad A L := by
  have le := sum_le_sum_of_subset
    (f := fun y => (neighborsIn A (blank L) y).card * extra (L y).card)
    (subset_univ (triples L))
  have eq (y) (i : y ∈ triples L) :
      (neighborsIn A (blank L) y).card * extra (L y).card =
        2 * (neighborsIn A (blank L) y).card := by
    rw [mem_triple.mp i,show extra 3 = 2 by rfl,mul_comm]
  rw [sum_congr rfl eq,← mul_sum] at le
  rw [links_flip]
  exact le

end Erdos151.MarkSums.TripleBlocks
