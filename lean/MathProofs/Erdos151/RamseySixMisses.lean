import MathProofs.Erdos151.RamseySixAccounting
import MathProofs.Erdos151.RamseyEightPairCut

/-! A group of three with at most five contacts misses a blank.
If it misses a leaf, it also misses the leaf's neighbor. With just
four contacts it misses two adjacent blanks of degree at least two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point} {a : Fin 6}

theorem missed_leaf (p : SixBudget A L) (j : a ∈ smallMarks L) (few : cost A L a ≤ 5)
    (m : x ∈ blank L) (zero : (neighborsIn A (group L a) x).card = 0)
    (lo : (neighborsIn A (blank L) x).card ≤ 1) (n : y ∈ blank L) (e : A.Adj x y) :
    (neighborsIn A (group L a) y).card = 0 := by
  obtain ⟨small,ind⟩ := p.private_part a
  have inc : dual A (blank L) x ∪ group L a ⊆ dual A (blank L ∪ group L a) x := by
    intro z i
    rcases mem_union.mp i with v|u
    · obtain ⟨b,ne,no⟩ := mem_dual.mp v
      exact mem_dual.mpr ⟨mem_union_left _ b,ne,no⟩
    refine mem_dual.mpr ⟨mem_union_right _ u,?_,?_⟩
    · rintro rfl
      exact disjoint_left.mp (blank_disjoint L a) m u
    intro f
    exact (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp zero)) ⟨z,mem_neighbors.mpr ⟨u,f⟩⟩
  have low := ((small.away (mem_union_left _ m)).restrict inc).into_maximum
    (show (group L a).card = 3 from (mem_filter.mp j).2) ind
    ((blank_disjoint L a).mono_left sdiff_subset)
  have out : y ∉ dual A (blank L) x := fun i => (mem_dual.mp i).2.2 e
  have total := links_mono (G := A) (U := group L a)
    (insert_subset n (show dual A (blank L) x ⊆ blank L from sdiff_subset))
  unfold links at total
  rw [sum_insert out] at total
  have := dual_size (G := A) m
  have := p.six
  unfold cost links at few
  omega

theorem five_miss (p : SixBudget A L) (j : a ∈ smallMarks L) (few : cost A L a ≤ 5) :
    ∃ z ∈ freeBlanks A L, (neighborsIn A (group L a) z).card = 0 ∧
      (2 ≤ (neighborsIn A (blank L) z).card ∨
        ∃ w ∈ freeBlanks A L, A.Adj z w ∧ (neighborsIn A (group L a) w).card = 0) := by
  obtain ⟨z,m,zero⟩ : ∃ z ∈ blank L, (neighborsIn A (group L a) z).card = 0 := by
    by_contra! all
    have line (z) (i : z ∈ blank L) : 1 ≤ (neighborsIn A (group L a) z).card :=
      Nat.one_le_iff_ne_zero.mpr (all z i)
    have := sum_le_sum line
    rw [sum_const,smul_eq_mul,p.six] at this
    unfold cost links at few
    omega
  refine ⟨z,missing_free p m zero,zero,?_⟩
  by_cases high : 2 ≤ (neighborsIn A (blank L) z).card
  · exact .inl high
  have pos := p.missing_degree (a := a) (mem_filter.mp j).2 m (by omega)
  rw [p.six] at pos
  unfold cost at few
  obtain ⟨w,u⟩ := card_pos.mp (show 0 < (neighborsIn A (blank L) z).card by omega)
  obtain ⟨n,e⟩ := mem_neighbors.mp u
  have miss := missed_leaf p j few m zero (by omega) n e
  exact .inr ⟨w,missing_free p n miss,e,miss⟩

theorem four_misses (p : SixBudget A L) (j : a ∈ smallMarks L) (few : cost A L a ≤ 4) :
    ∃ x ∈ freeBlanks A L, ∃ y ∈ freeBlanks A L, A.Adj x y ∧
      2 ≤ (neighborsIn A (blank L) x).card ∧ 2 ≤ (neighborsIn A (blank L) y).card ∧
      (neighborsIn A (group L a) x).card = 0 ∧ (neighborsIn A (group L a) y).card = 0 := by
  let D := (blank L).filter fun z => (neighborsIn A (group L a) z).card = 0
  have line (z) (_ : z ∈ blank L) :
      1 ≤ (neighborsIn A (group L a) z).card +
        if (neighborsIn A (group L a) z).card = 0 then 1 else 0 := by split <;> omega
  have total := sum_le_sum line
  rw [sum_const,smul_eq_mul,mul_one,p.six,sum_add_distrib,← card_filter] at total
  change 6 ≤ cost A L a + D.card at total
  obtain ⟨x,i,y,k,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  obtain ⟨m,u⟩ := mem_filter.mp i
  obtain ⟨n,v⟩ := mem_filter.mp k
  have three : (group L a).card = 3 := (mem_filter.mp j).2
  have := p.missing_degree three m (by omega)
  have := p.missing_degree three n (by omega)
  have := p.six
  unfold cost at few
  exact ⟨x,missing_free p m u,y,missing_free p n v,
    adjacent_misses p.toRows three m n ne.symm u v,by omega,by omega,u,v⟩

end Erdos151.MarkSums.SixBlanks
