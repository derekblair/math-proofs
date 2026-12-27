import MathProofs.Erdos151.RamseySevenCenters

/-! For an isolated triple x all doubles lie on the opposite side.
The doubles inside one center must have the same two marks.
One of them lies inside the other center as well. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}


theorem FourDoubles.same (p : FourDoubles A L) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (j : y ∈ triples L)
    (out : x ∉ block L (L y)) {d f : Point}
    (u : d ∈ under L (L y)) (v : f ∈ under L (L y)) : L d = L f := by
  have sub (z) (w : z ∈ under L (L y)) : L z ⊆ other (L x) ∩ L y := by
    obtain ⟨m,n⟩ := mem_filter.mp w
    have two : (L z).card = 2 := (mem_filter.mp m).2
    have := mem_triple.mp i
    have ne : x ≠ z := by intro eq; rw [eq] at this; omega
    have sub := near_triple p.rows (p.all_others (by omega) miss m ne)
    exact fun _ t => mem_inter.mpr ⟨sub t,n t⟩
  have small : (other (L x) ∩ L y).card ≤ 2 := by
    by_contra! large
    have eq : other (L x) ∩ L y = L y :=
      eq_of_subset_of_card_le inter_subset_right (by have := mem_triple.mp j; omega)
    have rev : other (L x) ∩ L y = other (L x) :=
      eq_of_subset_of_card_le inter_subset_left (by have := other_three (mem_triple.mp i); omega)
    apply out
    apply mem_block.mpr
    right
    rw [← eq,rev,other_other]
  have same (z) (w : z ∈ under L (L y)) : L z = other (L x) ∩ L y := by
    have two : (L z).card = 2 := (mem_filter.mp (mem_filter.mp w).1).2
    exact eq_of_subset_of_card_le (sub z w) (by omega)
  exact (same d u).trans (same f v).symm

theorem FourDoubles.shared (p : FourDoubles A L) {a b : Point}
    (c : Center A L a) (f : Center A L b)
    (left : (block L (L a)).card = 3) (right : (block L (L b)).card = 3) :
    ∃ d ∈ under L (L a), d ∈ under L (L b) := by
  have := p.under_center c left
  have := p.under_center f right
  have low := card_le_card (show under L (L a) ∪ under L (L b) ⊆ twice L from
    union_subset (filter_subset _ _) (filter_subset _ _))
  have := p.four
  have := card_union_add_card_inter (under L (L a)) (under L (L b))
  obtain ⟨d,m⟩ := card_pos.mp (show 0 < (under L (L a) ∩ under L (L b)).card by omega)
  exact ⟨d,mem_inter.mp m⟩

end Erdos151.MarkSums.TripleBlocks
