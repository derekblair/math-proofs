import MathProofs.Erdos151.RamseySevens94

/-! The two sevens cannot meet one another. Each needs two
triple neighbors. Common triples and missed eights together
cost at most four positions in their common neighborhood. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Excess93
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

structure Shared (A : SimpleGraph Point) (L : Point → Label) : Prop extends Contacts A L where
  apart : Independent A (sevens A)
  two : ∀ x ∈ sevens A, 2 ≤ (neighborsIn A (triples L) x).card
  limit : ∀ x ∈ sevens A, ∀ y ∈ sevens A, x ≠ y →
    (missed A L).card + (label A (triples L) x y).card ≤ 4
  edges : mass A (triples L) ≤ 10

theorem shared (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x))
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74)
    (floor : 40 ≤ ∑ x, (L x).card) : Shared A L := by
  have p := contacts h m cuts excess floor
  have eq := sixes_eq h m cuts excess floor
  have size := two_sevens h m cuts excess floor
  have low := p.within
  have high := p.outside
  obtain ⟨v,j⟩ := card_pos.mp (show 0 < (missed A L).card by omega)
  have apart : Independent A (sevens A) := by
    intro x y i k e
    exact h.thin.tf (mem_univ x) (mem_univ y) (mem_univ v) e
      (p.shared v j x i).symm (p.shared v j y k).symm
  have two (x) (i : x ∈ sevens A) : 2 ≤ (neighborsIn A (triples L) x).card := by
    have bound := low_need h.thin m x (mem_sevens.mp i).le
    have each (y) (k : y ∈ neighborsIn A univ x) :
        loss A y ≤ 2*(if y ∈ triples L then 1 else 0) := by
      have no : y ∉ sevens A := fun s => apart i s (mem_neighbors.mp k).2
      have := degrees h m cuts excess y
      rw [← eq]
      simp only [mem_sevens] at no
      simp only [loss,mem_sixes]
      split <;> omega
    have upper := sum_le_sum each
    rw [← mul_sum,restrict_count] at upper
    omega
  have limit (x) (i : x ∈ sevens A) (y) (k : y ∈ sevens A) (ne : x ≠ y) :
      (missed A L).card + (label A (triples L) x y).card ≤ 4 := by
    have dis : Disjoint (missed A L) (label A (triples L) x y) := by
      apply disjoint_left.mpr
      intro z u w
      exact (mem_sdiff.mp (mem_filter.mp u).1).2 (mem_union_left _ (mem_label.mp w).1)
    have sub : missed A L ∪ label A (triples L) x y ⊆ label A univ x y := by
      intro z u
      rcases mem_union.mp u with t|t
      · exact mem_label.mpr ⟨mem_univ _,(p.shared z t x i).symm,(p.shared z t y k).symm⟩
      exact mem_label.mpr ⟨mem_univ _,(mem_label.mp t).2⟩
    have cap := card_le_card sub
    rw [card_union_of_disjoint dis] at cap
    have := LowPairs.common h.thin ne (mem_sevens.mp i).le (mem_sevens.mp k).le (by decide)
    omega
  refine ⟨p,apart,two,limit,?_⟩
  have enough := sum_le_sum two
  rw [sum_const,smul_eq_mul,size,← links,links_flip] at enough
  obtain ⟨x,i,y,k,ne⟩ := one_lt_card.mp (show 1 < (sevens A).card by omega)
  have := limit x i y k ne
  omega

end Erdos151.MarkSums.Excess93
