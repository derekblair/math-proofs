import MathProofs.Erdos151.RamseyBudget127

/-! Bound the ordered products of the positive weights. Compare
each neighbor weight with its loss, allowing every unit above the
local minimum to be counted twice at the starting vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem supply127 (h : Thin A univ 8) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, loss A y) + 2*(sixes A).card = 126 := by
  have each (y) (i : y ∈ (univ : Finset Point)) :
      (neighborsIn A univ y).card * loss A y + 2*(if y ∈ sixes A then 1 else 0) +
        7*(neighborsIn A univ y).card = 56 := by
    have := no_fives127 h m none y
    have := h.deg i
    rcases (show (neighborsIn A univ y).card = 6 ∨ (neighborsIn A univ y).card = 7 ∨
        (neighborsIn A univ y).card = 8 by omega) with d|d|d <;>
      simp only [mem_sixes,loss,d] <;> decide
  have total := sum_congr rfl each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  rw [TripleWalks.by_middle]
  unfold mass at m
  omega

private theorem load_row127 (h : Rows A L) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) (x : Point) :
    (∑ y ∈ neighborsIn A univ x, extra (L x).card * extra (L y).card) +
      6 + 2*(if x ∈ sixes A then 1 else 0) + 2*(if x ∈ sevens A then 1 else 0) ≤
    4*extra (L x).card + 2*(∑ y ∈ neighborsIn A univ x, loss A y) := by
  have load := demand127 h.thin m none x
  have le (y) (_ : y ∈ neighborsIn A univ x) : extra (L y).card ≤ loss A y := by
    have := h.degree y
    unfold extra loss
    omega
  have bound := sum_le_sum le
  have small : extra (L x).card ≤ 2 := by
    have := no_fives127 h.thin m none x
    have := h.degree x
    unfold extra
    omega
  have atMost : (if x ∈ sixes A then 1 else 0) + (if x ∈ sevens A then 1 else 0) ≤ 1 := by
    simp only [mem_sixes,mem_sevens]
    split_ifs <;> omega
  rw [← mul_sum]
  rcases (show extra (L x).card = 0 ∨ extra (L x).card = 1 ∨
      extra (L x).card = 2 by omega) with d|d|d <;> rw [d] <;> omega

theorem weight127 (h : Rows A L) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) :
    weighted A (fun x => extra (L x).card) + 2*(sixes A).card ≤
      4*(∑ x, extra (L x).card) + 12 := by
  have total := sum_le_sum (s := univ) fun x _ => load_row127 h m none x
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have := distribution127 h.thin m none
  have := supply127 h.thin m none
  simp only [weighted,← mul_sum]
  omega

end Erdos151.MarkSums.WalkDeficit
