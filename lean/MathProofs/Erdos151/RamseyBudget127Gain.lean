import MathProofs.Erdos151.RamseyBudget127
import MathProofs.Erdos151.RamseyBlankLimits

/-! Charge the loss of every vertex to the restoration gain,
its positive weight and one unit for degree six. A triple pays
an extra five. Even dropping this charge rules out 39 incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

private theorem prices127 : ∀ i ≤ 3, ∀ d ≤ 8, 6 ≤ d → d+i ≤ 9 →
    24 + 5*(if i = 3 then 1 else 0) ≤
      gain i d + 3*(if d = 6 then 1 else 0) + 3*extra i + 3*d :=
  by decide +kernel

theorem gain127 (h : Rows A L) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) :
    54 + 5*(triples L).card ≤ gains A L + 3*(sixes A).card +
      3*(∑ x, extra (L x).card) := by
  have each (x) (i : x ∈ (univ : Finset Point)) :
      24 + 5*(if x ∈ triples L then 1 else 0) ≤
        gain (L x).card (neighborsIn A univ x).card +
          3*(if x ∈ sixes A then 1 else 0) + 3*extra (L x).card +
          3*(neighborsIn A univ x).card := by
    have lo := no_fives127 h.thin m none x
    have cap := h.degree x
    simp only [mem_triple,mem_sixes]
    exact prices127 _ (by omega) _ (h.thin.deg i) lo cap
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold gains
  unfold mass at m
  omega

private theorem shortfall127 {t : ℕ} (a : 3 ≤ t) (b : t ≤ 4) :
    (5+t)^2 + t^2 < 24*t + 4 := by
  interval_cases t <;> decide

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem floor40_127 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 254) (none : ∀ x, ¬ refund g.graph x) :
    40 ≤ ∑ x, (L x).card := by
  by_contra! small
  have s : (∑ x, (L x).card) = 39 := by have := long39 long ok; omega
  have h := of_layer g ok
  have count := h.singleton_count
  have lo : 3 ≤ (blank L).card := by omega
  have hi : (blank L).card ≤ 4 := by
    by_contra! many
    exact (not_le.mpr small) (five127_floor long ok (g.mass_eq.symm.trans m) many)
  have price := gain127 h m none
  have few := four_sixes127 h.thin m none
  have upper := weighted_bound h.thin.tf (fun x => extra (L x).card)
  have blanks := weighted_bound h.thin.tf (fun x => zeroWt (L x).card)
  rw [empty_weight] at blanks
  have wt : (∑ x, extra (L x).card) = 5 + (blank L).card := by
    rw [extra_weight,s]
    omega
  rw [wt] at price upper
  have lines := sum_nine ok g long s.le
  have fee := gain_fee h
  have bound := edge_bound h
  have := shortfall127 lo hi
  omega

end Erdos151.MarkSums.WalkDeficit
