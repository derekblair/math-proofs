import MathProofs.Erdos151.RamseyCutFork

/-! All doubles fit the center. Any two must therefore meet
the same two isolated ends, contrary to the cut at either end. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x d : Point}

theorem Fork.cut_leaf (f : Fork A L x) (lo : 254 ≤ mass A univ) (pay : 0 < spare A L d) :
    (∃ y ∈ neighborsIn A (triples L) x, A.Adj y d) ∧ L d ⊆ L x := by
  obtain ⟨u,i,v,j,ne⟩ := one_lt_card.mp
    (show 1 < (neighborsIn A (triples L) x).card by rw [f.degree] <;> decide)
  obtain ⟨y,k,hit⟩ : ∃ y ∈ neighborsIn A (triples L) x, A.Adj y d :=
    (f.cover_spare lo i j ne pay).elim (fun e => ⟨u,i,e⟩) (fun e => ⟨v,j,e⟩)
  refine ⟨⟨y,k,hit⟩,?_⟩
  have inc := near_triple f.split.rows hit
  rw [f.sides.2.2] at k
  rwa [mem_cls.mp k,other_other] at inc

private theorem two_ends (f : Fork A L x) (pay : 0 < spare A L d) :
    ∃ u ∈ outsideFork L x, ∃ v ∈ outsideFork L x, u ≠ v ∧ A.Adj u d ∧ A.Adj v d := by
  obtain ⟨a,i,b,j,edge⟩ := f.isolated_edge
  obtain ⟨u,k,l⟩ : ∃ u ∈ outsideFork L x, A.Adj u d :=
    (f.spend i j edge pay).elim (fun e => ⟨a,i,e⟩) (fun e => ⟨b,j,e⟩)
  let O := outsideFork L x
  have small := card_insert_le u (neighborsIn A O u)
  have deg : (neighborsIn A O u).card = 1 := (f.partner k).2
  obtain ⟨r,m,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert u (neighborsIn A O u)).card < O.card by
      have size : O.card = 4 := f.four
      omega)
  obtain ⟨s,n⟩ := card_pos.mp (show 0 < (neighborsIn A O r).card by
    rw [show (neighborsIn A O r).card = 1 from (f.partner m).2] <;> decide)
  obtain ⟨w,e⟩ := mem_neighbors.mp n
  refine ⟨u,k,?_⟩
  rcases f.spend m w e pay with h|h
  · exact ⟨r,m,fun eq => out (mem_insert.mpr (.inl eq.symm)),l,h⟩
  refine ⟨s,w,?_,l,h⟩
  intro eq
  rw [← eq] at e
  exact out (mem_insert.mpr (.inr (mem_neighbors.mpr ⟨m,e.symm⟩)))

set_option maxHeartbeats 800000 in
theorem Fork.cut_limit (f : Fork A L x) (lo : 254 ≤ mass A univ) :
    (twice L).card ≤ 1 := by
  by_contra! many
  obtain ⟨d,i,q,j,ne⟩ := one_lt_card.mp many
  have h := f.split.rows
  have di : (L d).card = 2 := (mem_filter.mp i).2
  have qj : (L q).card = 2 := (mem_filter.mp j).2
  have dp := double_spare h di
  have qp := double_spare h qj
  obtain ⟨⟨y,k,yd⟩,left⟩ := f.cut_leaf lo dp
  have right := (f.cut_leaf lo qp).2
  have same (a) (m : a ∈ outsideFork L x) (ad : A.Adj a d) : A.Adj a q := by
    obtain ⟨b,n⟩ := card_pos.mp (show 0 < (neighborsIn A (outsideFork L x) a).card by
      rw [(f.partner m).2] <;> decide)
    obtain ⟨w,e⟩ := mem_neighbors.mp n
    rcases f.spend m w e qp with yes|no
    · exact yes
    have sep := opposite_doubles h (mem_sdiff.mp m).1 (mem_sdiff.mp w).1 e ad no
    have bound := card_le_card (union_subset left right)
    rw [card_union_of_disjoint sep,di,qj,mem_triple.mp f.center] at bound
    omega
  obtain ⟨u,m,v,n,diff,ud,vd⟩ := two_ends f dp
  obtain ⟨yu,ay⟩ := f.apart_leaf k m
  obtain ⟨yv,vy⟩ := f.apart_leaf k n
  have cap := CutMissTriple.at_most_one h.thin (f.end_cut m).2
    (f.cut_six (mem_sdiff.mp m).1) (f.cut_six (mem_sdiff.mp n).1)
    (f.cut_six (mem_neighbors.mp k).1)
    (h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) ud.symm vd.symm)
    (fun e => ay e.symm) (fun e => vy e.symm) diff.symm yu yv
    ⟨d,mem_label.mpr ⟨mem_univ _,ud,yd⟩⟩
  exact ne (card_le_one_iff.mp cap (mem_label.mpr ⟨mem_univ _,ud,vd⟩)
    (mem_label.mpr ⟨mem_univ _,same u m ud,same v n vd⟩))

end Erdos151.MarkSums.TripleBlocks
