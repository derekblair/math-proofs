import MathProofs.Erdos151.RamseyCover75
import MathProofs.Erdos151.RamseyThree127

/-! At 129 edges the four cut bounds force at least two units
of neighbor loss everywhere. Adjust the loss at a vertex of
degree d by subtracting d(8-d) + 6d - 46. The resulting amounts
are nonnegative and sum to sixteen. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Loss129
open Frozen WalkDeficit

variable {A : SimpleGraph Point} {L : Point → Label}

def available (A : SimpleGraph Point) (x : Point) :=
  let d := (neighborsIn A univ x).card
  (∑ y ∈ neighborsIn A univ x, loss A y) + 46 - (d * loss A x + 6*d)

theorem need (h : Thin A univ 8) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x))
    (x : Point) :
    let d := (neighborsIn A univ x).card
    let u := ∑ y ∈ neighborsIn A univ x, loss A y
    2 ≤ u ∧ u + 46 = available A x + d * loss A x + 6*d := by
  have i := mem_univ x
  have size := dual_size (G := A) i
  rw [card_univ,Fintype.card_fin] at size
  have split := h.mass_split i
  have sum := around h x
  have low := min_five h x
  have high := h.deg i
  dsimp only [available]
  rw [show loss A x = 8 - (neighborsIn A univ x).card from rfl]
  rcases (show (neighborsIn A univ x).card = 5 ∨ (neighborsIn A univ x).card = 6 ∨
      (neighborsIn A univ x).card = 7 ∨ (neighborsIn A univ x).card = 8 by omega) with d|d|d|d
  · have := (active_inputs (V := Point)).at28 (h.away i) (by omega)
    rw [d]
    omega
  · have := (h.away i).floor84 (by omega)
    rw [d]
    omega
  · have := h.seven76 (by simp) i d
    rw [d]
    omega
  have := cuts x d
  rw [d]
  omega

theorem total (h : Thin A univ 8) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x)) :
    (∑ x, available A x) = 16 := by
  have all := sum_congr (s₁ := univ) rfl fun x _ => (need h m cuts x).2
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at all
  rw [TripleWalks.by_middle] at all
  unfold mass at m
  omega

private theorem spare {n d q : ℕ} (few : n ≤ 3) (cap : d+q ≤ 8) :
    n*(8-d) + 3*q + 3*d ≤ n*q + 24 := by
  interval_cases n <;> omega

theorem blanks (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x)) :
    2*(blank L).card + 3*(∑ x, extra (L x).card) ≤ 42 + blankLoad A L := by
  have lower := sum_le_sum (s := blank L) fun x _ => (need h.thin m cuts x).1
  rw [sum_const,smul_eq_mul,TripleWalks.by_middle] at lower
  have each (y) (i : y ∈ (univ : Finset Point)) :
      (neighborsIn A (blank L) y).card * loss A y + 3*extra (L y).card +
        3*(neighborsIn A univ y).card ≤
        (neighborsIn A (blank L) y).card * extra (L y).card + 24 := by
    have few : (neighborsIn A (blank L) y).card ≤ 3 :=
      h.blanks.cap _ (filter_subset _ _) ((neighbors_independent h.thin.tf i).subset
        (filter_subset_filter _ (subset_univ _)))
    have := h.thin.deg i
    have := h.degree y
    exact spare few (d := (neighborsIn A univ y).card) (q := extra (L y).card)
      (by unfold extra; omega)
  have all := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at all
  unfold mass at m
  unfold blankLoad
  omega

end Erdos151.MarkSums.Loss129
