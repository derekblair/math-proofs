import MathProofs.Erdos151.RamseyShortBlocks
import MathProofs.Erdos151.RamseyRepeatCharge

/-! A vertex with two triple neighbors forces at least three
copies in a single block. At 2t+p = 33 this costs six units of
positive load at the blanks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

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

theorem light_degree (h : Rows A L) (many : 16 ≤ (once L).card)
    (sum : 33 ≤ 2*(blank L).card + (once L).card) (light : blankLoad A L < 6)
    (x : Point) (i : x ∈ triples L) : (neighborsIn A (triples L) x).card ≤ 1 := by
  by_contra! large
  obtain ⟨y,j⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) x).card by omega)
  have := card_pos.mpr (show (neighborsIn A (triples L) y).Nonempty from
    ⟨x,mem_neighbors.mpr ⟨i,(mem_neighbors.mp j).2.symm⟩⟩)
  have := edge_charge h many i (mem_neighbors.mp j).1 (mem_neighbors.mp j).2
  have := triple_load A L
  omega

theorem triple_support (L : Point → Label) :
    triples L ⊆ supportOf (fun x => extra (L x).card) := by
  intro x i
  exact mem_filter.mpr ⟨mem_univ _,by simp [mem_triple.mp i,extra]⟩

theorem triple_shape (small : ∀ x, (L x).card ≤ 3) (x)
    (i : x ∈ supportOf (fun y => extra (L y).card)) :
    extra (L x).card = 1 + if x ∈ triples L then 1 else 0 := by
  have low : 0 < (L x).card - 1 := (mem_filter.mp i).2
  have := small x
  simp only [extra,mem_triple]
  split <;> omega

end Erdos151.MarkSums.TripleBlocks
