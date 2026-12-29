import MathProofs.Erdos151.RamseyPrice95Spare

/-! Removing the spare vertex from the positive neighbors of
the triple leaves at least four of them. Together with the three
blanks they form an independent set supported on three marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen WalkDeficit Loss129 TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem Price95.One.impossible (f : Price95.One A L) : False := by
  obtain ⟨x,size,unique⟩ := f.witness
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < (triples L).card by rw [f.sizes.1]; decide)
  have three := mem_triple.mp i
  let B := neighborsIn A (blank L) x
  let S := (neighborsIn A (positives L) v).erase x
  have four : 4 ≤ S.card := by
    have := (f.equality.2 v).1 three
    unfold S
    by_cases hit : x ∈ neighborsIn A (positives L) v
    · rw [card_erase_of_mem hit]
      omega
    rw [erase_eq_of_notMem hit]
    omega
  have empty (b) (j : b ∈ B) : (L b).card = 0 :=
    (mem_filter.mp (mem_neighbors.mp j).1).2
  have dis : Disjoint B S := by
    apply disjoint_left.mpr
    intro b j k
    have pos : 0 < extra (L b).card :=
      (mem_filter.mp (mem_neighbors.mp (mem_erase.mp k).2).1).2
    rw [empty b j,extra] at pos
    omega
  have apart {b y} (j : b ∈ B) (k : y ∈ S) (e : A.Adj b y) : False :=
    (mem_erase.mp k).1 (unique b j y (mem_neighbors.mp (mem_erase.mp k).2).1 e)
  have ind : Independent A (B ∪ S) := by
    have left : Independent A B := DoubleSides.side_ind f.rows.thin.tf _ _
    have right : Independent A S :=
      (DoubleSides.side_ind f.rows.thin.tf (positives L) v).subset (erase_subset _ _)
    intro a b j k e
    rcases mem_union.mp j with u|u <;> rcases mem_union.mp k with w|w
    · exact left u w e
    · exact apart u w e
    · exact apart w u e.symm
    exact right u w e
  have sub : (B ∪ S).biUnion L ⊆ other (L v) := by
    intro a j
    obtain ⟨y,k,hit⟩ := mem_biUnion.mp j
    rcases mem_union.mp k with b|s
    · rw [card_eq_zero.mp (empty y b)] at hit
      exact (notMem_empty _ hit).elim
    exact mem_other.mpr fun own =>
      disjoint_left.mp (f.rows.apart _ _ (mem_neighbors.mp (mem_erase.mp s).2).2) own hit
  have upper := card_le_card sub
  rw [other_three three] at upper
  have cap := f.rows.marks _ ind
  change B.card = 3 at size
  rw [card_union_of_disjoint dis,size] at cap
  omega

theorem private18_130 (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 5) : (once L).card ≤ 18 := by
  by_contra! high
  have n : (once L).card = 19 := by have := private19_130 h p long m low s t; omega
  refine Price95.One.impossible ⟨h,m,low,t,n,s,?_⟩
  have bound := five_blank_edges h t (by omega)
  have budget := p.budget h
  unfold RestorationBudget at budget
  have bonus := net_bonus h p long (n := 4) s (by decide)
  rw [show Nat.choose 4 2 = 6 by decide] at bonus
  omega

end Erdos151.MarkSums
