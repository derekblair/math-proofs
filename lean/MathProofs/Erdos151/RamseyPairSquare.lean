import MathProofs.Erdos151.RamseyPairSquareGraph

/-! On six distinct double labels with eight or more edges, two
labels that share a mark have at least two common neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.PairSquare
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}

private theorem three (two : ∀ z ∈ D, (L z).card = 2) (inj : Set.InjOn L ↑D)
    {B : Finset Point} (sub : B ⊆ D) (pair : B.card = 2) :
    3 ≤ (B.biUnion L).card := by
  by_contra! few
  have eq (v) (m : v ∈ B) : L v = B.biUnion L :=
    eq_of_subset_of_card_le (fun _ j => mem_biUnion.mpr ⟨v,m,j⟩)
      (by rw [two v (sub m)]; omega)
  have one : B.card ≤ 1 := card_le_one_iff.mpr fun {a b} i j =>
    inj (sub i) (sub j) ((eq a i).trans (eq b j).symm)
  omega

theorem overlap (h : Rows A L) (size : D.card = 6) (two : ∀ z ∈ D, (L z).card = 2)
    (inj : Set.InjOn L ↑D) (m : 16 ≤ mass A D) (u : x ∈ D) (v : y ∈ D)
    (ne : x ≠ y) (touch : ¬ Disjoint (L x) (L y)) : 2 ≤ (label A D x y).card := by
  by_contra! few
  have no : ¬ A.Adj x y := fun e => touch (h.apart _ _ e)
  obtain ⟨left,right,cross⟩ := square h.thin.tf size m u v ne no few
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  have first := three two inj (show B ⊆ D from filter_subset _ _) left
  have second := three two inj (show C ⊆ D from filter_subset _ _) right
  have dis : Disjoint (B.biUnion L) (C.biUnion L) := by
    apply disjoint_left.mpr
    intro r i j
    obtain ⟨b,mb,lb⟩ := mem_biUnion.mp i
    obtain ⟨c,mc,lc⟩ := mem_biUnion.mp j
    exact disjoint_left.mp (h.apart _ _ (cross b mb c mc)) lb lc
  have full : B.biUnion L ∪ C.biUnion L = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint dis,card_univ,Fintype.card_fin]
    omega
  obtain ⟨r,i,j⟩ := not_disjoint_iff.mp touch
  have allMarks : r ∈ B.biUnion L ∪ C.biUnion L := full.symm.subset (mem_univ _)
  rcases mem_union.mp allMarks with a|b
  · obtain ⟨z,mz,mark⟩ := mem_biUnion.mp a
    exact disjoint_left.mp (h.apart _ _ (mem_neighbors.mp mz).2) i mark
  obtain ⟨z,mz,mark⟩ := mem_biUnion.mp b
  exact disjoint_left.mp (h.apart _ _ (mem_neighbors.mp mz).2) j mark

end Erdos151.MarkSums.PairSquare
