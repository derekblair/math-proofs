import MathProofs.Erdos151.RamseyBudget127Price
import MathProofs.Erdos151.RamseyBudget127Marks

/-! A blank sees at least three units of loss. Each unit not
accounted for by positive weight can serve at most three blanks.
This last charge excludes seven blanks even without any triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

private theorem spare {n d q : ℕ} (k : n ≤ 3) (cap : d+q ≤ 8) :
    n*(8-d) + 3*q + 3*d ≤ n*q + 24 := by
  interval_cases n <;> omega

theorem blank_spare127 (h : Rows A L) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) :
    3*(blank L).card + 3*(∑ x, extra (L x).card) ≤ 54 + blankLoad A L := by
  have need (x) (_ : x ∈ blank L) : 3 ≤ ∑ y ∈ neighborsIn A univ x, loss A y := by
    have := demand127 h.thin m none x
    omega
  have lower := sum_le_sum need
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
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold mass at m
  unfold blankLoad
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem strong40_127 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 254) (none : ∀ x, ¬ refund g.graph x)
    (loose : ∀ x, ¬ tight g.graph x) (s : (∑ x, (L x).card) = 40) :
    12*(blank L).card + 13*(triples L).card ≤ 92 + (sixes g.graph).card ∧
      24*(blank L).card + 13*(triples L).card ≤ 164 + (sixes g.graph).card := by
  have h := of_layer g ok
  have contacts := six_contacts127 (covers_blanks ok)
  have ledger := contact_gain long ok g (by omega)
  have price := mixed127 h m none loose
  have load := blank_spare127 h m none
  have wt : (∑ x, extra (L x).card) = 6 + (blank L).card := by
    rw [extra_weight,s]
    omega
  rw [wt] at price load
  constructor <;> omega

end Erdos151.MarkSums.WalkDeficit
