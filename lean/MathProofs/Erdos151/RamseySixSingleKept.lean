import MathProofs.Erdos151.RamseySixSingleMass

/-! Count each nontriple where it can be adjoined to all the copies
of a side. A blank counted on neither side sees at least two triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label} {x : Point}

namespace Profile

private theorem blank_both (k : K.card = 3) (zero : (L x).card = 0)
    (l : x ∉ kept A L K) (r : x ∉ kept A L (other K)) :
    2 ≤ (neighborsIn A (triples L) x).card := by
  have hit (J : Label) (no : x ∉ kept A L J) : ∃ z ∈ cls L J, A.Adj x z := by
    by_contra! miss
    exact no (mem_filter.mpr ⟨mem_univ _,by omega,
      by rw [card_eq_zero.mp zero]; exact empty_subset _,miss⟩)
  obtain ⟨a,i,e⟩ := hit K l
  obtain ⟨b,j,f⟩ := hit (other K) r
  have sub := block_sub (L := L) k
  change 1 < (neighborsIn A (triples L) x).card
  refine one_lt_card.mpr ⟨a,mem_neighbors.mpr ⟨sub (mem_union_left _ i),e⟩,
    b,mem_neighbors.mpr ⟨sub (mem_union_right _ j),f⟩,?_⟩
  intro eq
  subst b
  have same : K = other K := (mem_cls.mp i).symm.trans (mem_cls.mp j)
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < K.card by omega)
  have other_mem : u ∈ other K := by rw [← same]; exact m
  exact mem_other.mp other_mem m

private theorem nontriple (p : HighSix.Profile A L) (k : K.card = 3)
    (out : x ∉ triples L) :
    4 + (if x ∈ fit L K then 1 else 0) ≤
      2*(neighborsIn A (triples L) x).card + (neighborsIn A (twice L) x).card +
      (if x ∈ kept A L K then 1 else 0) + (if x ∈ kept A L (other K) then 1 else 0) := by
  have outside := p.outer x
  have need := p.need x
  have small : (L x).card ≤ 2 := by rw [mem_triple] at out; have := p.small x; omega
  have keep (pos : 0 < (L x).card) (s : OnSide (L x) K) :
      x ∈ kept A L K ∨ x ∈ kept A L (other K) :=
    Or.imp (kept_nonblank p.rows small pos) (kept_nonblank p.rows small pos) s
  by_cases m : x ∈ fit L K
  · have two := mem_two.mp (mem_filter.mp m).1
    rw [if_pos m]
    rcases keep (by omega) (mem_filter.mp m).2 with i|i <;> rw [if_pos i] <;> omega
  rw [if_neg m]
  by_cases a : x ∈ kept A L K
  · rw [if_pos a]; omega
  by_cases b : x ∈ kept A L (other K)
  · rw [if_pos b]; omega
  have ne : (L x).card ≠ 1 := fun one =>
    (keep (by omega) (side_small K one.le)).elim a b
  by_cases z : (L x).card = 0
  · have := blank_both k z a b
    omega
  omega

set_option maxHeartbeats 600000 in
theorem single_kept (p : HighSix.Profile A L) (k : K.card = 3) :
    2*mass A (triples L) + links A (triples L) (twice L) + (fit L K).card ≤
      16 + (kept A L K).card + (kept A L (other K)).card := by
  let S := univ \ triples L
  have sub : fit L K ⊆ S := by
    intro z m
    have := mem_two.mp (mem_filter.mp m).1
    exact mem_sdiff.mpr ⟨mem_univ _,by rw [mem_triple]; omega⟩
  have size : S.card = 28 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,p.six]
  have total := sum_le_sum (s := S) fun _ i => p.nontriple k (mem_sdiff.mp i).2
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← card_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub,size] at total
  change 28*4 + (fit L K).card ≤ 2*links A S (triples L) + links A S (twice L) +
    (S ∩ kept A L K).card + (S ∩ kept A L (other K)).card at total
  have l := card_le_card (show S ∩ kept A L K ⊆ kept A L K from inter_subset_right)
  have r := card_le_card (show S ∩ kept A L (other K) ⊆ kept A L (other K) from inter_subset_right)
  have t := sum_le_sum (s := triples L) fun _ i => p.low i
  rw [sum_const,smul_eq_mul,p.six] at t
  change links A (triples L) univ ≤ 6*6 at t
  have d := sum_le_sum (s := twice L) fun z i =>
    show (neighborsIn A univ z).card ≤ 7 by
      have := p.rows.degree z
      rw [mem_two.mp i] at this
      omega
  rw [sum_const,smul_eq_mul,p.eight] at d
  change links A (twice L) univ ≤ 8*7 at d
  have split : Disjoint S (triples L) := sdiff_disjoint
  have full : S ∪ triples L = univ := sdiff_union_of_subset (subset_univ _)
  have a := links_add (G := A) (U := triples L) split
  have b := links_add (G := A) (U := twice L) split
  rw [full,links_flip A univ,links_self] at a
  rw [full,links_flip A univ] at b
  omega

end Profile

end Erdos151.MarkSums.HighSix
