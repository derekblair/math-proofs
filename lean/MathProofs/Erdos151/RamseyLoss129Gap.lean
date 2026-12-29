import MathProofs.Erdos151.RamseyLoss129Support

/-! When all loss is on the positive support, every vertex
sees it. A vertex of degree five needs two such neighbors.
Reverse the edges to count its unused loss twice. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Loss129
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem gap (h : Rows A L) :
    (∑ x ∈ positives L, ∑ y ∈ neighborsIn A univ x, extra (L y).card) ≤
      ∑ x ∈ positives L, ∑ y ∈ neighborsIn A univ x, loss A y := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have := h.degree y
  unfold extra loss
  omega

private theorem contacts (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x))
    (zero : (∑ x, outside A L x) = 0) (x : Point) :
    1 ≤ (neighborsIn A (positives L) x).card ∧
      ((neighborsIn A univ x).card = 5 → 2 ≤ (neighborsIn A (positives L) x).card) := by
  have each (y) (_ : y ∈ neighborsIn A univ x) :
      loss A y ≤ 3*(if y ∈ positives L then 1 else 0) := by
    have low := min_five h.thin y
    have none := single_le_sum (s := univ) (f := outside A L)
      (fun _ _ => Nat.zero_le _) (mem_univ y)
    rw [zero] at none
    simp only [positives,supportOf,mem_filter,mem_univ,true_and,outside] at none ⊢
    by_cases pos : 0 < extra (L y).card
    · rw [if_pos pos]
      unfold loss
      omega
    rw [if_neg pos] at none ⊢
    omega
  have high := sum_le_sum each
  rw [← mul_sum,restrict_count] at high
  have := (need h.thin m cuts x).1
  refine ⟨by omega,?_⟩
  intro five
  have i := mem_univ x
  have size := dual_size (G := A) i
  rw [card_univ,Fintype.card_fin] at size
  have := (active_inputs (V := Point)).at28 (h.thin.away i) (by omega)
  have := h.thin.mass_split i
  have := around h.thin x
  omega

private theorem reverse_table : ∀ d ≤ 8, ∀ i ≤ 4, 5 ≤ d → d+i ≤ 9 →
    ∀ n ≤ 8, 1 ≤ n → (d = 5 → 2 ≤ n) →
    n*extra i + (8-d) + (if i = 3 then 1 else 0) ≤
      n*(8-d) + extra i + (if i = 3 then d-5 else 0) := by decide +kernel

theorem strict_gap (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x))
    (zero : (∑ x, outside A L x) = 0) (w : (∑ x, extra (L x).card) = 12) :
    (∑ x ∈ positives L, ∑ y ∈ neighborsIn A univ x, extra (L y).card) +
        2 + (triples L).card ≤
      (∑ x ∈ positives L, ∑ y ∈ neighborsIn A univ x, loss A y) +
        (∑ x ∈ triples L, aboveFive A x) := by
  have each (x) (i : x ∈ (univ : Finset Point)) :
      (neighborsIn A (positives L) x).card * extra (L x).card + loss A x +
          (if (L x).card = 3 then 1 else 0) ≤
        (neighborsIn A (positives L) x).card * loss A x + extra (L x).card +
          (if (L x).card = 3 then aboveFive A x else 0) := by
    have lo := min_five h.thin x
    have cap := h.degree x
    have hi := (card_le_card (filter_subset_filter _ (subset_univ (positives L)) :
      neighborsIn A (positives L) x ⊆ neighborsIn A univ x)).trans (h.thin.deg i)
    obtain ⟨one,two⟩ := contacts h m cuts zero x
    exact reverse_table _ (h.thin.deg i) (L x).card (by omega) lo cap _ hi one two
  have all := sum_le_sum each
  simp only [sum_add_distrib,← card_filter,← sum_filter,sum_const,smul_eq_mul,
    mul_one,loss_total h.thin m,w] at all
  rw [TripleWalks.by_middle,TripleWalks.by_middle]
  unfold triples
  omega

end Erdos151.MarkSums.Loss129
