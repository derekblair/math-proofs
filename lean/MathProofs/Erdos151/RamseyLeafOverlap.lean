import MathProofs.Erdos151.RamseyLeafExclusion
import MathProofs.Erdos151.RamseyWalkBalance

/-! If two independent sixes share two neighbors, a third
independent six meets their combined neighborhoods at most once. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {x y z : Point}

theorem third_six (h : Thin A univ 8)
    (a : x ∈ sixes A) (b : y ∈ sixes A) (c : z ∈ sixes A)
    (i : y ∈ dual A univ x) (j : z ∈ dual A univ x) (k : z ∈ dual A univ y)
    (full : (label A univ x y).card = 2) :
    (label A univ x z ∪ label A univ y z).card ≤ 1 := by
  have inside : z ∈ dual A (dual A univ x) y :=
    mem_dual.mpr ⟨j,(mem_dual.mp k).2⟩
  have low := no_leaf_rows.bound h x y i (mem_sixes.mp a) (mem_sixes.mp b) full z inside
  let R := neighborsIn A (dual A (dual A univ x) y) z
  have five : 5 ≤ R.card := low.resolve_right (fun t => by
    have := mem_sixes.mp c
    have := t.2.1
    omega)
  have dis : Disjoint R (label A univ x z ∪ label A univ y z) := by
    apply disjoint_left.mpr
    intro v u m
    have out := mem_dual.mp (mem_neighbors.mp u).1
    rcases mem_union.mp m with l|r
    · exact (mem_dual.mp out.1).2.2 (mem_label.mp l).2.1
    exact out.2.2 (mem_label.mp r).2.1
  have inc : R ∪ (label A univ x z ∪ label A univ y z) ⊆ neighborsIn A univ z :=
    union_subset (filter_subset_filter _ (subset_univ _))
      (union_subset (filter_subset_filter _ (subset_univ _))
        (filter_subset_filter _ (subset_univ _)))
  have bound := card_le_card inc
  rw [card_union_of_disjoint dis,mem_sixes.mp c] at bound
  omega

end Erdos151.MarkSums.WalkDeficit
