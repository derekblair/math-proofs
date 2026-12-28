import MathProofs.Erdos151.RamseyOppositeCopies
import MathProofs.Erdos151.RamseySixCells

/-! A repeated triple label can support at most one double
meeting both copies. The common opposite triple uses the other place. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix HighSix.Full

def repeats (A : SimpleGraph Point) (L : Point → Label) (K : Label) :=
  (twice L).filter fun x => 2 ≤ (neighborsIn A (cls L K) x).card

theorem repeat_cost (p : Five A L) (k : K.card = 3) :
    2*(repeats A L K).card ≤ (cls L K).card := by
  by_cases pos : 0 < (repeats A L K).card
  · obtain ⟨a,i⟩ := card_pos.mp pos
    have t := (mem_filter.mp i).2.trans
      (card_le_card (show neighborsIn A (cls L K) a ⊆ cls L K from filter_subset _ _))
    have n := le_antisymm (p.copies k) t
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp n
    obtain ⟨z,u,e,f⟩ := p.common_copy k ne eq
    have sub : insert z (repeats A L K) ⊆ label A univ x y := by
      intro w j
      rcases mem_insert.mp j with rfl|m
      · exact mem_label.mpr ⟨mem_univ _,e,f⟩
      have all := eq_of_subset_of_card_le
        (show neighborsIn A (cls L K) w ⊆ cls L K from filter_subset _ _)
        (n.le.trans (mem_filter.mp m).2)
      rw [eq] at all
      exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp
        (all.symm.subset (mem_insert_self _ _))).2.symm,
        (mem_neighbors.mp (all.symm.subset (by simp : y ∈ ({x,y} : Finset Point)))).2.symm⟩
    have out : z ∉ repeats A L K := by
      intro j
      have two := mem_two.mp (mem_filter.mp j).1
      rw [mem_cls.mp u,other_three k] at two
      omega
    have bound := card_le_card sub
    rw [card_insert_of_notMem out] at bound
    have both : ({x,y} : Finset Point) ⊆ triples L := by
      rw [← eq]
      exact (show cls L K ⊆ block L K from subset_union_left).trans (block_sub k)
    have := LowPairs.common p.rows.thin ne
      (mem_sixes.mp (p.sub (both (mem_insert_self _ _)))).le
      (mem_sixes.mp (p.sub (both (by simp)))).le (by decide)
    omega
  omega

def repeated (A : SimpleGraph Point) (L : Point → Label) (K : Label) :=
  repeats A L K ∪ repeats A L (other K)

theorem repeated_le (p : Five A L) (k : K.card = 3) :
    2*(repeated A L K).card ≤ (block L K).card := by
  unfold repeated
  rw [block_size]
  have := card_union_le (repeats A L K) (repeats A L (other K))
  have := p.repeat_cost k
  have := p.repeat_cost (other_three k)
  omega

theorem twice_inside (p : Five A L) {x : Point} (d : x ∈ twice L)
    (hit : 2 ≤ (neighborsIn A (block L K) x).card) :
    x ∈ repeated A L K := by
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (L x).card by rw [mem_two.mp d]; decide)
  have away (y) (j : y ∈ neighborsIn A (block L K) x) : a ∉ L y :=
    disjoint_left.mp (p.rows.apart _ _ (mem_neighbors.mp j).2) i
  by_cases m : a ∈ K
  · refine mem_union_right _ (mem_filter.mpr ⟨d,hit.trans (card_le_card ?_)⟩)
    intro y j
    obtain ⟨b,e⟩ := mem_neighbors.mp j
    exact mem_neighbors.mpr ⟨mem_cls.mpr ((mem_block.mp b).resolve_left
      (fun eq => away y j (by rw [eq]; exact m))),e⟩
  refine mem_union_left _ (mem_filter.mpr ⟨d,hit.trans (card_le_card ?_)⟩)
  intro y j
  obtain ⟨b,e⟩ := mem_neighbors.mp j
  exact mem_neighbors.mpr ⟨mem_cls.mpr ((mem_block.mp b).resolve_right
    (fun eq => away y j (by rw [eq,mem_other]; exact m))),e⟩

end Erdos151.MarkSums.WalkDeficit.Five
