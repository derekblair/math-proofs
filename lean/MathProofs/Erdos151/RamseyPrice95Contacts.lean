import MathProofs.Erdos151.RamseyPrice95
import MathProofs.Erdos151.RamseyLoss129Support

/-! When the positive labels account for eleven of the twelve
units of loss, each vertex has a positive neighbor. A degree-five
triple uses the one spare unit and must have two such neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Price95
open Frozen WalkDeficit Loss129

variable {A : SimpleGraph Point} {L : Point → Label}

private def unused (A : SimpleGraph Point) (L : Point → Label) (x : Point) :=
  loss A x - extra (L x).card

private theorem one_unit (h : Rows A L) (m : mass A univ = 260)
    (w : (∑ x, extra (L x).card) = 11) : (∑ x, unused A L x) = 1 := by
  have each (x) (i : x ∈ (univ : Finset Point)) :
      unused A L x + extra (L x).card + (neighborsIn A univ x).card = 8 := by
    have := h.thin.deg i
    have := h.degree x
    unfold unused loss extra
    omega
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,w,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold mass at m
  omega

theorem contacts (h : Rows A L) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)
    (w : (∑ x, extra (L x).card) = 11) (x : Point) :
    1 ≤ (neighborsIn A (positives L) x).card ∧
      ((neighborsIn A univ x).card = 5 → (L x).card = 3 →
        2 ≤ (neighborsIn A (positives L) x).card) := by
  have out : x ∉ neighborsIn A univ x := fun j => (mem_neighbors.mp j).2.ne rfl
  have all := sum_le_sum_of_subset (f := unused A L)
    (subset_univ (insert x (neighborsIn A univ x)))
  rw [sum_insert out,one_unit h m w] at all
  have bound (k : ℕ) (cap : ∀ y ∈ neighborsIn A univ x, (L y).card ≤ k+1) :
      (∑ y ∈ neighborsIn A univ x, loss A y) ≤
        k * (neighborsIn A (positives L) x).card +
          ∑ y ∈ neighborsIn A univ x, unused A L y := by
    have each (y) (j : y ∈ neighborsIn A univ x) :
        loss A y ≤ k * (if y ∈ positives L then 1 else 0) + unused A L y := by
      have := cap y j
      simp only [positives,supportOf,mem_filter,mem_univ,true_and,unused,extra]
      split <;> simp only [mul_one,mul_zero] <;> omega
    have total := sum_le_sum each
    rwa [sum_add_distrib,← mul_sum,restrict_count] at total
  constructor
  · have := low x
    have := bound 3 (by
      intro y _
      have := h.degree y
      have := min_five h.thin y
      omega)
    omega
  intro five tri
  have paid : unused A L x = 1 := by rw [unused,loss,five,tri,extra]
  have two := bound 2 (by
    intro y j
    have cap : (L x ∪ L y).card ≤ 6 := by simpa using card_le_univ (L x ∪ L y)
    rw [card_union_of_disjoint (h.apart _ _ (mem_neighbors.mp j).2),tri] at cap
    omega)
  have size := dual_size (G := A) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at size
  have := (active_inputs (V := Point)).at28 (h.thin.away (mem_univ x)) (by omega)
  have := h.thin.mass_split (mem_univ x)
  have := around h.thin x
  omega

end Erdos151.MarkSums.Price95
