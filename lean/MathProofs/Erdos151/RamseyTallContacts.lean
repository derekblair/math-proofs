import MathProofs.Erdos151.RamseyTallPairs
import MathProofs.Erdos151.RamseySupportCost
import MathProofs.Erdos151.RamseyFiveContacts

/-! Keep the extra blank contacts forced by all full private
groups in the slope-nine bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {X : Point → Finset Point} {L : Point → Label}

theorem group_contact_line (h : Rows A L) (c : CoversBlanks A L) (lo : 4 ≤ (blank L).card)
    (a : Fin 6) :
    ((blank L).card - 4) * (group L a).card + 12 ≤
      links A (blank L) (row L a) + 2*(blank L).card := by
  have cap := h.private_cap a
  have floor := row_contact_floor h c a
  split at floor
  next full => rw [full]; omega
  have := Nat.mul_le_mul_left ((blank L).card - 4)
    (show (group L a).card ≤ 3 by omega)
  omega

theorem full_group_contacts (h : Rows A L) (c : CoversBlanks A L) (lo : 4 ≤ (blank L).card) :
    ((blank L).card - 4) * (once L).card + 72 ≤
      (∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card) + 12*(blank L).card := by
  have each (a : Fin 6) (_ : a ∈ univ) := group_contact_line h c lo a
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← Frozen.private_total,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,row_contacts] at total
  omega

set_option synthInstance.maxSize 2048 in
theorem forty_weight (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (g : ResidualGraph 118 134 X) (m : mass g.graph univ = 252)
    (s : (∑ x, (L x).card) = 40) (lo : 4 ≤ (blank L).card) :
    ((blank L).card - 4) * (once L).card + 2*gains g.graph L ≤
      weighted g.graph (fun x => extra (L x).card) + 10 + 2*(blank L).card := by
  have h := of_layer g ok
  have lines := sum_nine_through41 ok g long (by omega)
  have fee := gain_fee h
  have ledger := contact_ledger h
  have contacts := full_group_contacts h (covers_blanks ok) lo
  omega

end Erdos151.MarkSums
