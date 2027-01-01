import MathProofs.Erdos151.RamseySixShared

/-! Each populated side requires doubles on the opposite side.
Comparing these requirements with the partition bound restricts
the two class sizes and their pools of doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

namespace Tight

private theorem one_need (p : Tight A L) (k : K.card = 3) (pos : 1 ≤ (cls L K).card) :
    5 ≤ 2*(cls L (other K)).card + (pool L (other K)).card := by
  obtain ⟨x,i⟩ := card_pos.mp pos
  have t : x ∈ triples L := block_sub k (mem_union_left _ i)
  have := p.toProfile.demand t
  have := card_le_card (opposite_class p.rows k i)
  have := card_le_card (Full.pool_sub p.toProfile i)
  omega

theorem size_three (p : Tight A L) (k : K.card = 3) (b : (block L K).card = 3) :
    5 ≤ (fit L K).card := by
  have l := p.one_need k
  have r := p.one_need (other_three k)
  have u := Full.pair_need p.toProfile k
  have v := Full.pair_need p.toProfile (other_three k)
  rw [other_other] at r v
  have := block_size L K
  have := pool_split L K
  omega

set_option maxHeartbeats 800000 in
theorem size_four (p : Tight A L) (k : K.card = 3) (b : (block L K).card = 4) :
    4 ≤ (fit L K).card ∧ 1 ≤ (cls L K).card ∧ 1 ≤ (cls L (other K)).card := by
  have l := Full.pair_need p.toProfile k
  have r := Full.pair_need p.toProfile (other_three k)
  have u := Full.three_need p.toProfile k
  have v := Full.three_need p.toProfile (other_three k)
  rw [other_other] at r v
  have := p.low_sum
  have := Full.fit_cost p.toProfile k
  have := block_size L K
  have := pool_split L K
  omega

private theorem large_sides (p : Tight A L) (k : K.card = 3) (b : 5 ≤ (block L K).card) :
    2 ≤ (cls L K).card ∧ 2 ≤ (cls L (other K)).card := by
  have u := Full.three_need p.toProfile k
  have v := Full.three_need p.toProfile (other_three k)
  rw [other_other] at v
  have := p.low_sum
  have := Full.fit_cost p.toProfile k
  have := block_size L K
  have := pool_split L K
  omega

set_option maxHeartbeats 800000 in
theorem size_five (p : Tight A L) (k : K.card = 3) (b : (block L K).card = 5) :
    4 ≤ (fit L K).card ∧
    ((fit L K).card = 4 → 2 ≤ (pool L K).card →
      (cls L K).card = 2 ∧ (cls L (other K)).card = 3 ∧
      (pool L K).card = 3 ∧ (pool L (other K)).card = 1) := by
  obtain ⟨a,c⟩ := p.large_sides k b.ge
  have l := Full.two_against_three p.toProfile k a
  have r := Full.two_against_three p.toProfile (other_three k) c
  have u := Full.three_need p.toProfile k
  have v := Full.three_need p.toProfile (other_three k)
  rw [other_other] at r v
  have := block_size L K
  have := pool_split L K
  omega

set_option maxHeartbeats 800000 in
theorem size_six (p : Tight A L) (k : K.card = 3) (b : (block L K).card = 6) :
    2 ≤ (cls L K).card ∧ 2 ≤ (cls L (other K)).card ∧
    2 ≤ (fit L K).card ∧ (fit L K).card ≤ 3 := by
  obtain ⟨a,c⟩ := p.large_sides k (by omega)
  have l := Full.two_against_three p.toProfile k a
  have r := Full.two_against_three p.toProfile (other_three k) c
  have u := Full.three_need p.toProfile k
  have v := Full.three_need p.toProfile (other_three k)
  rw [other_other] at r v
  have := p.low_sum
  have := Full.fit_cost p.toProfile k
  have := block_size L K
  have := pool_split L K
  omega

end Tight
end Erdos151.MarkSums.HighSix
