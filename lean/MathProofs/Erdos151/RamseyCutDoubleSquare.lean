import MathProofs.Erdos151.RamseyCutDoubleLeaves
import MathProofs.Erdos151.RamseyCutSquares

/-! If the two-unit payer and three triples form a square
separated from the remaining triples, just one unit can
reach the latter. They form a second square with three
deletions attaining 83 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.CutDouble
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x d : Point} {U B : Finset Point}

set_option maxHeartbeats 800000 in
theorem square (q : CutDouble A L x) (spend : spare A L d = 2) (mem : d ∈ U)
    (sep : Disjoint U B) (nu : U.card = 4) (nb : B.card = 4)
    (du : ∀ u ∈ U, (neighborsIn A univ u).card = 6)
    (iu : ∀ u ∈ U, 2 ≤ (neighborsIn A U u).card)
    (sub : B ⊆ triples L) (cover : triples L ⊆ U ∪ B)
    (apart : ∀ u ∈ U, ∀ b ∈ B, ¬ A.Adj u b) : False := by
  have p := q.data
  have db (b) (i : b ∈ B) := q.six (sub i)
  have eq (b) (i : b ∈ B) : neighborsIn A (triples L) b = neighborsIn A B b := by
    refine Subset.antisymm ?_ (filter_subset_filter _ sub)
    intro v j
    obtain ⟨k,e⟩ := mem_neighbors.mp j
    exact mem_neighbors.mpr ⟨(mem_union.mp (cover k)).resolve_left
      (fun l => apart v l b i e.symm),e⟩
  have ne : x ≠ d := by intro e; rw [← e,q.one] at spend; omega
  let R := (univ : Finset Point) \ {x,d}
  have left : (∑ w ∈ R, spare A L w) = 1 := by
    have total := sum_sdiff (f := spare A L) (subset_univ {x,d})
    rw [sum_pair ne,q.one,spend,p.budget] at total
    unfold R
    omega
  have inc (b) (i : b ∈ B) : neighborsIn A univ b ⊆ R := by
    intro z j
    obtain ⟨_,e⟩ := mem_neighbors.mp j
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact (q.away (sub i)).2 e.symm
    exact apart _ mem b i e.symm
  have ib (b) (i : b ∈ B) : 2 ≤ (neighborsIn A B b).card := by
    have cap := sum_le_sum_of_subset (f := spare A L) (inc b i)
    have need := spare_row p.rows p.edge b
    rw [mem_triple.mp (sub i),eq b i] at need
    omega
  obtain ⟨w,j,pay⟩ := q.rest ne spend.le
  have outside : w ∉ B := by
    intro k
    rw [p.no_spare q.two.ge q.miss (sub k)] at pay
    omega
  have upper := four_exterior p.rows.thin nb (fun b i => (db b i).le) ib outside
  have many : 3 ≤ (B \ neighborsIn A B w).card := by
    rw [card_sdiff_of_subset (show neighborsIn A B w ⊆ B from filter_subset _ _)]
    omega
  refine no_cut_squares p.rows.thin sep nu nb du db iu ib apart (many.trans (card_le_card ?_))
  intro b k
  obtain ⟨i,no⟩ := mem_sdiff.mp k
  refine mem_filter.mpr ⟨i,?_⟩
  have out : w ∉ neighborsIn A univ b := fun t =>
    no (mem_neighbors.mpr ⟨i,(mem_neighbors.mp t).2.symm⟩)
  have bound := sum_le_sum_of_subset (f := spare A L)
    (insert_subset (show w ∈ R from j) (inc b i))
  rw [sum_insert out,left] at bound
  have cut := cut_account p.rows b
  rw [p.edge,db b i,eq b i,(square_opposite p.rows.thin nb ib i).1] at cut
  omega

end Erdos151.MarkSums.TripleBlocks.CutDouble
