import MathProofs.Erdos151.RamseyBudget127Gain
import MathProofs.Erdos151.RamseyBudget127Load
import MathProofs.Erdos151.RamseyFortyOneGain

/-! At forty incidences charge the six contacts required at
each blank. At five blanks the full groups improve the price. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem six_contacts127 (c : CoversBlanks A L) :
    6*(blank L).card ≤ ∑ a, links A (blank L) (row L a) := by
  have each (a : Fin 6) (_ : a ∈ univ) :
      (blank L).card ≤ links A (blank L) (row L a) := by
    have low := sum_le_sum (s := blank L) fun x m =>
      (show 1 ≤ (neighborsIn A (row L a) x).card from card_pos.mpr (c a x m))
    rw [sum_const,smul_eq_mul,mul_one] at low
    exact low
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  exact total

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem limits40_127 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 254) (none : ∀ x, ¬ refund g.graph x)
    (s : (∑ x, (L x).card) = 40) :
    6*(blank L).card + 10*(triples L).card ≤ 46 + 4*(sixes g.graph).card ∧
      ((blank L).card = 5 → (triples L).card ≤ 2) := by
  have h := of_layer g ok
  have c := covers_blanks ok
  have ledger := contact_gain long ok g (by omega)
  have gainBound := gain127 h m none
  have weight := weight127 h m none
  have wt : (∑ x, extra (L x).card) = 6 + (blank L).card := by
    rw [extra_weight,s]
    omega
  rw [wt] at gainBound weight
  constructor
  · have := six_contacts127 c
    omega
  intro five
  have small (x) : (L x).card ≤ 3 := by
    have := h.degree x
    have := no_fives127 h.thin m none x
    omega
  have := count_triples small
  have := five_contacts h c five
  have := four_sixes127 h.thin m none
  rw [row_contacts] at ledger
  omega

end Erdos151.MarkSums.WalkDeficit
