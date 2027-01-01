import MathProofs.Erdos151.RamseySixReachLabels

/-! With at least eight edges among six distinct doubles, the three
doubles that miss a triple with three contacts all fit its label. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {y : Point}

theorem Data.dense_side (p : Data A L D) (inj : Set.InjOn L ↑D)
    (b : (L y).card = 3) (side : (neighborsIn A D y).card = 3) (m : 16 ≤ mass A D) :
    ∀ z ∈ D \ neighborsIn A D y, L z ⊆ L y := by
  intro z hz
  apply back_pair p.rows p.two inj b
  let C := neighborsIn A D y
  let W := (D \ C).erase z
  change z ∈ D \ C at hz
  change 2 ≤ (neighborsIn A C z).card
  by_contra! few
  have sub : C ⊆ D := filter_subset _ _
  have ind : Independent A C := side_ind p.rows.thin.tf D y
  have three : C.card = 3 := side
  have two : W.card = 2 := by
    change ((D \ C).erase z).card = 2
    rw [card_erase_of_mem hz,card_sdiff_of_subset sub,p.size,three]
  have allW (u) (i : u ∈ C) (w) (j : w ∈ W) : A.Adj u w := by
    obtain ⟨v,k,ne⟩ := exists_mem_ne (show 1 < C.card by omega) u
    have touch : ¬ Disjoint (L u) (L v) := by
      intro dis
      have t := card_le_card (union_subset (near_triple p.rows (mem_neighbors.mp i).2)
        (near_triple p.rows (mem_neighbors.mp k).2))
      rw [card_union_of_disjoint dis,p.two u (sub i),p.two v (sub k),other_three b] at t
      omega
    have big := PairSquare.overlap p.rows p.size p.two inj m (sub i) (sub k) ne.symm touch
    have inc : label A D u v ⊆ W := by
      intro r l
      obtain ⟨d,e,f⟩ := mem_label.mp l
      refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨d,fun h => ind i h e⟩⟩
      intro same
      rw [same] at e f
      exact ne (card_le_one_iff.mp (show (neighborsIn A C z).card ≤ 1 by omega)
        (mem_neighbors.mpr ⟨k,f.symm⟩) (mem_neighbors.mpr ⟨i,e.symm⟩))
    have eq := eq_of_subset_of_card_le inc (by omega)
    exact (mem_label.mp (eq.symm.subset j)).2.1
  obtain ⟨d,out⟩ := mem_sdiff.mp hz
  have deg : 2 ≤ (neighborsIn A D z).card := by
    have := six_delete p.rows.thin.tf p.size d
    omega
  have avoid (v) (i : v ∈ C) : ¬ A.Adj z v := by
    intro e
    have inc : neighborsIn A D z ⊆ neighborsIn A C z := by
      intro w j
      obtain ⟨h,f⟩ := mem_neighbors.mp j
      refine mem_neighbors.mpr ⟨?_,f⟩
      by_contra miss
      have l : w ∈ W := mem_erase.mpr ⟨f.ne.symm,mem_sdiff.mpr ⟨h,miss⟩⟩
      exact p.rows.thin.tf (mem_univ z) (mem_univ v) (mem_univ w) e f (allW v i w l)
    have := card_le_card inc
    omega
  have inc : neighborsIn A D z ⊆ W := by
    intro w j
    obtain ⟨h,f⟩ := mem_neighbors.mp j
    exact mem_erase.mpr ⟨f.ne.symm,mem_sdiff.mpr ⟨h,fun i => avoid w i f⟩⟩
  have eq := eq_of_subset_of_card_le inc (two.le.trans deg)
  have sw : W ⊆ D := (erase_subset _ _).trans sdiff_subset
  apply p.no_four inj sw (insert_subset d sub) two (by rw [card_insert_of_notMem out,three])
  intro w i v j
  rcases mem_insert.mp j with rfl|k
  · exact (mem_neighbors.mp (eq.symm.subset i)).2.symm
  exact (allW v k w i).symm

end Erdos151.MarkSums.SixPairs
