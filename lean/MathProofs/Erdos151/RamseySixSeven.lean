import MathProofs.Erdos151.RamseyTripleNeighbors

/-! At 126 edges and seven units of excess, every degree is at least
six. The rounded deficit count then bounds the number of sixes by
eight. Its equality case fixes the number of low neighbors at every
vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

def sixes (A : SimpleGraph Point) := univ.filter fun y => (neighborsIn A univ y).card = 6
def sevens (A : SimpleGraph Point) := univ.filter fun y => (neighborsIn A univ y).card = 7

theorem mem_sixes : x ∈ sixes A ↔ (neighborsIn A univ x).card = 6 := by simp [sixes]
theorem mem_sevens : x ∈ sevens A ↔ (neighborsIn A univ x).card = 7 := by simp [sevens]

private theorem deletion_payment (i d : ℕ) (low : 5 ≤ d) (high : d ≤ 8) (cap : d+i ≤ 9) :
    2*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) +
      5*(if d = 5 then 1 else 0) + smallDeficit 7 i d ≤
    cutCost d + 4 + 2*(if i = 4 then 1 else 0) := by
  have floor : cutCost d = 2*(7-d) + 3*(if d = 5 then 1 else 0) := by
    interval_cases d <;> rfl
  rw [floor]
  unfold zeroWt smallDeficit
  split_ifs <;> omega

/-- The deficit below seven at small labels pays the extra two units
for each four-mark label. A five would now cost at least 14 + 5. -/
theorem six_lower (h : Rows A L) (m : mass A univ = 252)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 75)
    (x : Point) : 6 ≤ (neighborsIn A univ x).card := by
  have each (y : Point) (_ : y ∈ univ) :
      2*((L y).card + 2*zeroWt (L y).card + (if y ∈ once L then 1 else 0)) +
        5*(if (neighborsIn A univ y).card = 5 then 1 else 0) +
        smallDeficit 7 (L y).card (neighborsIn A univ y).card ≤
      cutCost (neighborsIn A univ y).card + 4 + 2*(if (L y).card = 4 then 1 else 0) := by
    simp only [mem_once]
    exact deletion_payment _ _ (min_five h.thin y) (h.thin.deg (mem_univ y)) (h.degree y)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have budget := cut_budget h
  have packed := quad_deficit h 7
  rw [m] at budget packed
  unfold quads at packed
  by_contra! small
  have := min_five h.thin x
  have := card_pos.mpr (show (univ.filter fun y => (neighborsIn A univ y).card = 5).Nonempty
    from ⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
  omega

private theorem rounded_count (h : Thin A univ 8) (m : mass A univ = 252)
    (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card) :
    9*(sixes A).card + (∑ x, (neighborsIn A univ x).card * rounded (neighborsIn A univ x).card) =
      (∑ x, needed (neighborsIn A univ x).card) + 72 := by
  have line (d : ℕ) (a : 6 ≤ d) (b : d ≤ 8) :
      9*(if d = 6 then 1 else 0) + d * rounded d + 7*d = needed d + 54 := by
    interval_cases d <;> rfl
  have total := sum_congr (s₁ := univ) rfl fun x i => line _ (lo x) (h.deg i)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at total
  unfold mass at m
  unfold sixes
  omega

private theorem missing (h : Thin A univ 8) (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card)
    (y : Point) : (neighborsIn A univ y).card + 2*(if y ∈ sixes A then 1 else 0) +
      (if y ∈ sevens A then 1 else 0) = 8 := by
  have := lo y
  have := h.deg (mem_univ y)
  simp only [mem_sixes,mem_sevens]
  split_ifs <;> omega

theorem degree_counts (h : Thin A univ 8) (m : mass A univ = 252)
    (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card) :
    (sixes A).card ≤ 8 ∧ 2*(sixes A).card + (sevens A).card = 20 := by
  have count := rounded_count h m lo
  have bound := rounded_budget h m
  have total := sum_congr (s₁ := univ) rfl fun y _ => missing h lo y
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold mass at m
  omega

private theorem at_neighbors (A : SimpleGraph Point) (S : Finset Point) (x : Point) :
    (∑ y ∈ neighborsIn A univ x, if y ∈ S then 1 else 0) = (neighborsIn A S x).card := by
  rw [← card_filter]
  congr 1
  ext y
  simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]

theorem six_seven_row (h : Thin A univ 8) (m : mass A univ = 252)
    (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card) (x : Point) :
    11 ≤ (neighborsIn A univ x).card + 2*(neighborsIn A (sixes A) x).card +
      (neighborsIn A (sevens A) x).card := by
  have total := sum_congr (s₁ := neighborsIn A univ x) rfl fun y _ => missing h lo y
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,at_neighbors,at_neighbors,
    sum_const,smul_eq_mul] at total
  have line := deficit_line h x
  unfold rowsum at line
  omega

theorem rounded_exact (h : Thin A univ 8) (m : mass A univ = 252)
    (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card) (eight : (sixes A).card = 8) (x : Point) :
    (neighborsIn A (sixes A) x).card + (neighborsIn A (sevens A) x).card =
      needed (neighborsIn A univ x).card := by
  have line (y : Point) (_ : y ∈ neighborsIn A univ x) :
      rounded (neighborsIn A univ y).card =
        (if y ∈ sixes A then 1 else 0) + (if y ∈ sevens A then 1 else 0) := by
    have := lo y
    have := h.deg (mem_univ y)
    simp only [mem_sixes,mem_sevens,rounded]
    split_ifs <;> omega
  have eq := sum_congr rfl line
  rw [sum_add_distrib,at_neighbors,at_neighbors] at eq
  rw [← eq]
  by_contra ne
  have per := rounded_row_lower h m
  have strict := sum_lt_sum per ⟨x,mem_univ _,lt_of_le_of_ne (per x (mem_univ _)) ne.symm⟩
  rw [TripleWalks.by_middle] at strict
  have := rounded_count h m lo
  omega

end Erdos151.MarkSums.TripleBlocks
