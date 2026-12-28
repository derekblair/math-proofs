import MathProofs.Erdos151.RamseySevenRoomLimits

/-! At 126 edges with no unused degree and excess six the positive
vertices consist of six triples and eight doubles. The local deletion
bound is now a count entirely on those fourteen vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

structure Profile (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  small : ∀ x, (L x).card ≤ 3
  six : (triples L).card = 6
  eight : (twice L).card = 8
  need : ∀ x, 2 + (L x).card ≤ 2*(neighborsIn A (triples L) x).card +
    (neighborsIn A (twice L) x).card
  outer : ∀ x, 3 ≤ 2*(neighborsIn A (triples L) x).card +
    (neighborsIn A (twice L) x).card

theorem mem_two : x ∈ twice L ↔ (L x).card = 2 := by simp [twice]

theorem profile (h : Rows A L) (m : mass A univ = 252)
    (full : (∑ x, (L x).card) + (blank L).card = 54)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74) :
    HighSix.Profile A L := by
  have small (x) : (L x).card ≤ 3 := by
    by_contra! big
    have i : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,by
      have := min_five h.thin x
      have := h.degree x
      omega⟩
    have := quad_shortfall h i
    have := quad_degree h i
    have := card_le_card (filter_subset_filter (A.Adj x) (subset_univ (twice L)))
    change (neighborsIn A (twice L) x).card ≤ (neighborsIn A univ x).card at this
    omega
  have sz := count_triples small
  have six : (triples L).card = 6 := by omega
  have empty : (quads L).card = 0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro x i
    have t : (L x).card = 4 := (mem_filter.mp i).2
    have := small x
    omega
  have eight : (twice L).card = 8 := by have := exact_doubles h; omega
  have low (x) : (neighborsIn A univ x).card + 2*(if x ∈ triples L then 1 else 0) +
      (if x ∈ twice L then 1 else 0) ≤ 8 := by
    have := h.degree x
    have := h.thin.deg (mem_univ x)
    simp only [mem_two,mem_triple]
    split_ifs <;> omega
  have eq (x) : (neighborsIn A univ x).card + 2*(if x ∈ triples L then 1 else 0) +
      (if x ∈ twice L then 1 else 0) = 8 := by
    by_contra ne
    have b := sum_lt_sum (s := univ) (fun y _ => low y)
      ⟨x,mem_univ _,lt_of_le_of_ne (low x) ne⟩
    simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
      sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
    unfold mass at m
    omega
  have lo (x) : 6 ≤ (neighborsIn A univ x).card := by
    have := eq x
    simp only [mem_two,mem_triple] at this
    split_ifs at this <;> omega
  have t : sixes A = triples L := by
    ext x
    have := eq x
    simp only [mem_two,mem_triple,mem_sixes] at this ⊢
    split_ifs at this <;> omega
  have d : sevens A = twice L := by
    ext x
    have := eq x
    simp only [mem_two,mem_triple,mem_sevens] at this ⊢
    split_ifs at this <;> omega
  have line := six_seven_row h.thin m lo
  rw [t,d] at line
  refine ⟨h,small,six,eight,?_,?_⟩
  · intro x
    have := line x
    have := h.degree x
    omega
  intro x
  have := line x
  have := h.thin.deg (mem_univ x)
  omega

end Erdos151.MarkSums.HighSix
