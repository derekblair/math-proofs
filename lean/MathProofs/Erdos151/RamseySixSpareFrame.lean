import MathProofs.Erdos151.RamseySixSparePair
import MathProofs.Erdos151.RamseySixDistinct

/-! The two degree-six vertices together see every triple and every
closed blank. Only one triple is common to them, and none of the
closed blanks is common. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.Spare42
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

structure Frame (A : SimpleGraph Point) (L : Point → Label) (y z : Point) : Prop where
  data : Data A L
  free : (freeBlanks A L).card = 2
  left : ∀ v, A.Adj y v → v ∈ triples L ∪ closedSet A L
  right : ∀ v, A.Adj z v → v ∈ triples L ∪ closedSet A L
  apart : Disjoint (neighborsIn A (closedSet A L) y) (neighborsIn A (closedSet A L) z)
  common : (neighborsIn A (triples L) y ∩ neighborsIn A (triples L) z).card = 1

theorem Data.full_row (p : Data A L) (two : spare A L y = 2)
    (hits : (neighborsIn A (closedSet A L) y).card = 2) :
    (neighborsIn A (triples L) y).card = 4 ∧ ∀ v, A.Adj y v → v ∈ triples L ∪ closedSet A L := by
  have pay : 0 < spare A L y := by omega
  have inc := filter_subset_filter (A.Adj y) (subset_univ (triples L ∪ closedSet A L))
  change neighborsIn A (triples L ∪ closedSet A L) y ⊆ neighborsIn A univ y at inc
  have count := links_split (G := A) (U := {y}) (separate A L)
  simp only [links,sum_singleton] at count
  have := (p.low pay).2
  have := p.sees_four pay
  have := card_le_card inc
  have eq := eq_of_subset_of_card_le inc (by omega)
  refine ⟨by omega,?_⟩
  intro v e
  exact (mem_neighbors.mp (eq.symm.subset (mem_neighbors.mpr ⟨mem_univ _,e⟩))).1

theorem Data.frame (p : Data A L) (ne : y ≠ z) (l : spare A L y = 2) (r : spare A L z = 2) :
    Frame A L y z := by
  have cover {U : Finset Point} (need : ∀ v ∈ U, 2 ≤ ∑ w ∈ neighborsIn A univ v, spare A L w) :
      neighborsIn A U y ∪ neighborsIn A U z = U := by
    refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    intro v j
    by_cases e : A.Adj v y
    · exact mem_union_left _ (mem_neighbors.mpr ⟨j,e.symm⟩)
    have hit := (p.force (y := y) (by omega) e (need v j)).2 z ne.symm (by omega)
    exact mem_union_right _ (mem_neighbors.mpr ⟨j,hit.symm⟩)
  have a := card_union_add_card_inter (neighborsIn A (closedSet A L) y)
    (neighborsIn A (closedSet A L) z)
  rw [cover (U := closedSet A L) (fun _ i => p.need i)] at a
  have := p.four
  have := p.room (y := y) l.ge
  have := p.room (y := z) r.ge
  have size : (closedSet A L).card = 4 := by omega
  have free : (freeBlanks A L).card = 2 := by
    unfold closedSet at size
    rw [card_sdiff_of_subset (show freeBlanks A L ⊆ blank L from filter_subset _ _),p.base.six] at size
    omega
  obtain ⟨first,left⟩ := p.full_row l (by omega)
  obtain ⟨second,right⟩ := p.full_row r (by omega)
  have need (v) (i : v ∈ triples L) : 2 ≤ ∑ w ∈ neighborsIn A univ v, spare A L w := by
    have t := spare_row p.seven.rows p.seven.edge v
    have := triple_limit p.base v i
    have := mem_triple.mp i
    omega
  have b := card_union_add_card_inter (neighborsIn A (triples L) y) (neighborsIn A (triples L) z)
  rw [cover need,p.seven.size] at b
  exact ⟨p,free,left,right,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)),by omega⟩

theorem Frame.nonfree (f : Frame A L y z) {w : Point}
    (hits : ∀ v, A.Adj w v → v ∈ triples L ∪ closedSet A L) (i : x ∈ freeBlanks A L) :
    x ≠ w ∧ ¬ A.Adj x w := by
  have no (v) (j : v ∈ freeBlanks A L) (e : A.Adj w v) : False := by
    rcases mem_union.mp (hits _ e) with a|b
    · have zero : (L v).card = 0 := (mem_filter.mp (mem_filter.mp j).1).2
      have := mem_triple.mp a
      omega
    exact (mem_sdiff.mp b).2 j
  refine ⟨?_,fun e => no x i e.symm⟩
  intro eq
  obtain ⟨v,j,k⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset Point).card < (freeBlanks A L).card by rw [card_singleton,f.free]; decide)
  have e := free_edge f.data.base i j (fun n => k (mem_singleton.mpr n.symm))
  rw [eq] at e
  exact no v j e

end Erdos151.MarkSums.SixBlanks.Spare42
