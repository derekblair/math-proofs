import MathProofs.Erdos151.RamseySixApartEndsRow

/-! If the two triples outside a four-vertex block are nonadjacent,
their double neighborhoods cover all eight doubles and overlap in two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point} {K : Label}

namespace Tight

theorem no_isolates (p : Tight A L) (k : K.card = 3)
    (left : (cls L K).card = 2) (right : (cls L (other K)).card = 2)
    (rest : triples L \ block L K = {x,y}) (ne : x ≠ y) (no : ¬ A.Adj x y) : False := by
  let B := neighborsIn A (twice L) x
  let C := neighborsIn A (twice L) y
  have i : x ∈ triples L := (mem_sdiff.mp (show x ∈ triples L \ block L K by rw [rest]; simp)).1
  have j : y ∈ triples L := (mem_sdiff.mp (show y ∈ triples L \ block L K by rw [rest]; simp)).1
  have l : 5 ≤ B.card := (end_need p.toProfile k rest).2 no
  have r : 5 ≤ C.card :=
    (end_need p.toProfile k (rest.trans (pair_comm _ _))).2 (fun e => no e.symm)
  have sub : B ∪ C ⊆ twice L := union_subset (filter_subset _ _) (filter_subset _ _)
  have bound : (B ∩ C).card ≤ 2 := by
    have h := joint p.toProfile i j ne
    exact (Nat.le_add_left _ _).trans h
  have := card_union_add_card_inter B C
  have := card_le_card sub
  have := p.eight
  have cover := eq_of_subset_of_card_le sub (by omega)
  have three : 3 ≤ (B \ C).card := by have := card_sdiff_add_card_inter B C; omega
  have common : 2 ≤ (other (L y) ∩ other (L x)).card := by
    obtain ⟨w,m⟩ := card_pos.mp (show 0 < (B ∩ C).card by omega)
    obtain ⟨h,g⟩ := mem_inter.mp m
    have inc := apart_inter (near_triple p.rows (mem_neighbors.mp g).2)
      (near_triple p.rows (mem_neighbors.mp h).2)
    exact (mem_two.mp (mem_neighbors.mp h).1).symm.le.trans (card_le_card inc)
  have finish {H : Label} (h : H.card = 3)
      (a : (cls L H).card = 2) (b : (cls L (other H)).card = 2)
      (outside : triples L \ block L H = {x,y}) (small : (other (L x) ∩ H).card ≤ 1) :
      False := by
    have many := pair_need p.toProfile (other_three h) b.ge
    rw [other_other,a] at many
    obtain ⟨big,placed⟩ := p.apart_pool outside small (by omega) l cover common
    exact p.apart_row h b outside small big cover three placed
  by_cases small : (other (L x) ∩ K).card ≤ 1
  · exact finish k left right rest small
  have := cell_partition (other (L x)) K
  have := other_three (mem_triple.mp i)
  exact finish (other_three k) right (by rw [other_other,left])
    (by rw [block_other,rest]) (by omega)

end Tight

end Erdos151.MarkSums.HighSix
