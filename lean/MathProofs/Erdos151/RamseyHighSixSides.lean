import MathProofs.Erdos151.RamseyHighSixClasses

/-! Count the union of three double neighborhoods, subtracting pairwise overlaps. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
private theorem union_three {S T U D : Finset Point}
    (s : S ⊆ D) (t : T ⊆ D) (u : U ⊆ D) :
    S.card + T.card + U.card ≤
      D.card + (S ∩ T).card + (S ∩ U).card + (T ∩ U).card := by
  have := card_le_card (union_subset (union_subset s t) u)
  have := card_union_add_card_inter S T
  have a := card_union_add_card_inter (S ∪ T) U
  rw [union_inter_distrib_right] at a
  have := card_union_le (S ∩ U) (T ∩ U)
  omega

set_option maxHeartbeats 800000 in
theorem three_need (p : HighSix.Profile A L) (k : K.card = 3) (many : 3 ≤ (cls L K).card) :
    9 ≤ 3*(cls L (other K)).card + (pool L (other K)).card := by
  have sub : cls L K ⊆ triples L := fun _ i => block_sub k (mem_union_left _ i)
  have pair (x y) (i : x ∈ cls L K) (j : y ∈ cls L K) (ne : x ≠ y) :
      (neighborsIn A (triples L) x).card + (neighborsIn A (triples L) y).card +
        (neighborsIn A (twice L) x ∩ neighborsIn A (twice L) y).card ≤
        (cls L (other K)).card + 2 := by
    have := joint p (sub i) (sub j) ne
    have := card_le_card (union_subset (opposite_class p.rows k i) (opposite_class p.rows k j))
    have := card_union_add_card_inter (neighborsIn A (triples L) x) (neighborsIn A (triples L) y)
    omega
  obtain ⟨x,i,y,j,ne⟩ := one_lt_card.mp (show 1 < (cls L K).card by omega)
  obtain ⟨z,m,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset Point).card < (cls L K).card by rw [card_pair_eq_two_iff.mpr ne]; omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  have := pair x y i j ne
  have := pair z x m i out.1
  have := pair z y m j out.2
  have := union_three (pool_sub p m) (pool_sub p i) (pool_sub p j)
  have := p.demand (sub i)
  have := p.demand (sub j)
  have := p.demand (sub m)
  omega

set_option maxHeartbeats 1200000 in
theorem shapes (p : Full A L) (k : K.card = 3) (large : 4 ≤ (block L K).card) :
    ((block L K).card = 4 ∧ 2 ≤ (pool L K).card ∧ 2 ≤ (pool L (other K)).card) ∨
    ((block L K).card = 6 ∧ (fit L K).card = 2) := by
  have side {J : Label} (j : J.card = 3) :
      (2 ≤ (cls L J).card → 6 ≤ 2*(cls L (other J)).card + (pool L (other J)).card) ∧
      (2 ≤ (cls L J).card → (cls L (other J)).card = 3 → 1 ≤ (pool L (other J)).card) ∧
      (3 ≤ (cls L J).card → 9 ≤ 3*(cls L (other J)).card + (pool L (other J)).card) :=
    ⟨pair_need p.toProfile j,two_against_three p.toProfile j,three_need p.toProfile j⟩
  have l := side k
  have r := side (other_three k)
  rw [other_other] at r
  have := p.fit_bound k
  have := pool_split L K
  have := block_size L K
  have := card_le_card (block_sub (L := L) k)
  have := p.six
  omega

end Full

end Erdos151.MarkSums.HighSix
