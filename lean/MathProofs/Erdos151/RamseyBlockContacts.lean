import MathProofs.Erdos151.RamseyTwoPartitions
import MathProofs.Erdos151.RamseyMarkSlots
import MathProofs.Erdos151.RamseyMissedSeven

/-! With sixteen or more private vertices, no triple label occurs
five times. If the blanks can afford at most ten contacts to triples,
a single partition cannot accommodate six of the seven triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

theorem class_four (h : Rows A L) (k : K.card = 3) (many : 16 ≤ (once L).card) :
    (cls L K).card ≤ 4 := by
  have each (a) (i : a ∈ K) : (cls L K).card + (group L a).card ≤ 6 := by
    have inside (y) (j : y ∈ cls L K) := (mem_cls.mp j).subset
    have two (y) (j : y ∈ cls L K) : 2 ≤ (L y).card := by rw [mem_cls.mp j,k] <;> decide
    have t := mark_slots h inside two i
    have eq : ((cls L K).filter fun y => a ∈ L y) = cls L K :=
      Subset.antisymm (filter_subset _ _) fun y j =>
        mem_filter.mpr ⟨j,by rw [mem_cls.mp j]; exact i⟩
    rw [eq,k] at t
    exact t
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_const,smul_eq_mul,k] at total
  have bound := private_bound h (other K)
  rw [other_three k] at bound
  have split := private_split L K
  unfold privateSum at bound split
  omega

theorem one_charge (h : Rows A L) (s : BothSides L K) :
    2*(blank L).card + (once L).card + 4*(block L K).card ≤
      42 + links A (blank L) (triples L) := by
  have each (y : Point) (_ : y ∈ univ) :
      2*zeroWt (L y).card + (if y ∈ once L then 1 else 0) ≤ partitionCost (L y) K := by
    by_cases empty : (L y).card = 0
    · simp [mem_once,card_eq_zero.mp empty,zeroWt,partitionCost,entryCost]
    by_cases one : (L y).card ≤ 1
    · have := cost_one (show (L y).card ≤ 2 by omega) (side_small K one)
      simp only [zeroWt,mem_once]
      split_ifs <;> omega
    simp only [zeroWt,mem_once]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter] at total
  have monotone := links_mono (G := A) (U := blank L) (block_sub (L := L) s.three)
  rw [links_flip A (block L K),links_flip A (triples L)] at monotone
  have := partition_charge h s
  omega

theorem block_five (h : Rows A L) (k : K.card = 3)
    (many : 16 ≤ (once L).card) (high : 32 ≤ 2*(blank L).card + (once L).card)
    (few : links A (blank L) (triples L) ≤ 10) : (block L K).card ≤ 5 := by
  by_contra! six
  have := class_four h k many
  have := class_four h (other_three k) many
  have := block_size L K
  have side : BothSides L K := ⟨k,by omega,by omega⟩
  have := one_charge h side
  omega

theorem SevenExcess.occupied (p : SevenExcess A L) (h : Rows A L)
    (lo : 2 ≤ (block L K).card) (hi : (block L K).card ≤ 5) (k : K.card = 3)
    {x : Point} (i : x ∈ cls L K) : BothSides L K := by
  have := card_pos.mpr (show (cls L K).Nonempty from ⟨x,i⟩)
  have := block_size L K
  have pos : 1 ≤ (cls L (other K)).card := by
    by_contra! none
    have empty := card_eq_zero.mp (show (cls L (other K)).card = 0 by omega)
    have ind : Independent A (block L K) := by
      obtain ⟨v,m⟩ := card_pos.mp (show 0 < K.card by omega)
      rw [block,empty,union_empty]
      exact (h.row_ind v).subset fun y j =>
        mem_filter.mpr ⟨mem_univ _,by rw [mem_cls.mp j]; exact m⟩
    have zero : mass A (block L K) = 0 := links_independent ind
    have sub := block_sub (L := L) k
    have := card_sdiff_add_card_eq_card sub
    have := p.size
    have := p.twelve
    have := block_split h k _ (Subset.refl _) sub
    have := small_block h (show triples L \ block L K ⊆ triples L from sdiff_subset)
      (by omega) (by omega)
    omega
  exact ⟨k,by omega,by omega⟩

end Erdos151.MarkSums.TripleBlocks
