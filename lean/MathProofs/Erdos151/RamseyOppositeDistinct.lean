import MathProofs.Erdos151.RamseyOppositeSixth

/-! In blocks of order at most three, two copies force a third
vertex. With six sixes, no double seeing only this block can
use both copies. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix HighSix.Full

private theorem repeated_three (p : Five A L) (k : K.card = 3)
    (small : (block L K).card ≤ 3) {d : Point} (i : d ∈ repeats A L K) :
    (block L K).card = 3 ∧
      ((sixes A).card = 6 → (neighborsIn A (triples L) d).card = 3) := by
  obtain ⟨m,t⟩ := mem_filter.mp i
  have n := le_antisymm (p.copies k) (t.trans
    (card_le_card (show neighborsIn A (cls L K) d ⊆ cls L K from filter_subset _ _)))
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp n
  obtain ⟨z,u,e,f⟩ := p.common_copy k ne eq
  have positive := card_pos.mpr (show (cls L (other K)).Nonempty from ⟨z,u⟩)
  have bs := block_size L K
  have three : (block L K).card = 3 := by omega
  refine ⟨three,fun six => ?_⟩
  have opp : cls L (other K) = {z} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr u) (by rw [card_singleton]; omega)).symm
  obtain ⟨v,out,sz⟩ := p.sixth six
  obtain ⟨a,b⟩ := p.both_copies k three eq opp e f sz
  have full := eq_of_subset_of_card_le
    (show neighborsIn A (cls L K) d ⊆ cls L K from filter_subset _ _) (n.le.trans t)
  rw [eq] at full
  have common : {z,v,d} ⊆ label A univ x y := by
    refine insert_subset (mem_label.mpr ⟨mem_univ _,e,f⟩)
      (insert_subset (mem_label.mpr ⟨mem_univ _,a,b⟩) (singleton_subset_iff.mpr ?_))
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (full.symm.subset
      (mem_insert_self _ _))).2.symm,(mem_neighbors.mp (full.symm.subset
      (by simp : y ∈ ({x,y} : Finset Point)))).2.symm⟩
  have both : ({x,y} : Finset Point) ⊆ triples L := by
    rw [← eq]
    exact (show cls L K ⊆ block L K from subset_union_left).trans (block_sub k)
  have := LowPairs.common p.rows.thin ne
    (mem_sixes.mp (p.sub (both (mem_insert_self _ _)))).le
    (mem_sixes.mp (p.sub (both (by simp)))).le (by decide)
  have tz : z ∈ triples L := block_sub k (mem_union_right _ u)
  have zv : z ≠ v := fun q => out (q ▸ tz)
  have zd : z ≠ d := by
    intro q
    subst d
    have := mem_two.mp m
    have := mem_triple.mp tz
    omega
  by_cases q : v = d
  · rwa [← q]
  have cap := card_le_card common
  rw [card_insert_of_notMem (by simp [zv,zd]),card_pair_eq_two_iff.mpr q] at cap
  omega

theorem distinct_small (p : Five A L) (k : K.card = 3)
    (small : (block L K).card ≤ 3) {d : Point} (i : d ∈ repeated A L K) :
    (block L K).card = 3 ∧
      ((sixes A).card = 6 → (neighborsIn A (triples L) d).card = 3) := by
  rcases mem_union.mp i with l|r
  · exact p.repeated_three k small l
  have t := p.repeated_three (other_three k) (by rwa [block_other]) r
  rwa [block_other] at t

end Erdos151.MarkSums.WalkDeficit.Five
