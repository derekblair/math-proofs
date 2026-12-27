import MathProofs.Erdos151.RamseyRepeatCharge

/-! At 41 incidences retain the positive load in addition to the
row contacts. A pair of length-eight rows may still lose one edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem six_extra_gain (h : Rows A L) (m : mass A univ = 252)
    (s : (∑ x, (L x).card) = 41)
    (counts : ((blank L).card = 5 ∧ (once L).card = 23) ∨
      ((blank L).card = 6 ∧ (once L).card = 21)) :
    (∀ x, (L x).card ≤ 3) ∧
      ((blank L).card = 5 → 31 ≤ gains A L) ∧ ((blank L).card = 6 → 28 ≤ gains A L) := by
  have cost := deletion_charge h
  rw [m,s] at cost
  have none : (quads L).card = 0 := by
    rcases counts with ⟨t,p⟩|⟨t,p⟩ <;> omega
  constructor
  · intro x
    by_contra! many
    have := min_five h.thin x
    have := h.degree x
    have := card_pos.mpr (show (quads L).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    omega
  obtain ⟨f,lo,pay,gain⟩ := support_cost h m
  rw [extra_weight,s] at gain
  have size := LowPairs.extra_support L
  have cases : f = 0 ∨ f = 1 ∨ 2 ≤ f := by omega
  rcases counts with ⟨t,p⟩|⟨t,p⟩ <;> rcases cases with a|a|a <;> omega

set_option synthInstance.maxSize 2048 in
theorem contact_gain (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (s : (∑ x, (L x).card) ≤ 41) :
    1038 + 10*(blank L).card + (∑ a, links g.graph (blank L) (row L a)) +
       blankLoad g.graph L + 2*gains g.graph L ≤
      weighted g.graph (fun x => extra (L x).card) + 28*(∑ x, (L x).card) := by
  have h := of_layer g ok
  have lines := sum_nine_through41 ok g long s
  have fee := gain_fee h
  have ledger := loaded_ledger h
  omega

set_option synthInstance.maxSize 2048 in
theorem gain_through41 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (s : (∑ x, (L x).card) ≤ 41) (lo : 4 ≤ (blank L).card) :
    1110 + ((blank L).card - 4)*(once L).card + blankLoad g.graph L + 2*gains g.graph L ≤
      weighted g.graph (fun x => extra (L x).card) + 28*(∑ x, (L x).card) + 2*(blank L).card := by
  have h := of_layer g ok
  have ledger := contact_gain long ok g s
  rw [row_contacts] at ledger
  have contacts := full_group_contacts h (covers_blanks ok) lo
  omega

set_option synthInstance.maxSize 2048 in
theorem gain41 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (s : (∑ x, (L x).card) = 41) (lo : 4 ≤ (blank L).card) :
    ((blank L).card - 4)*(once L).card + blankLoad g.graph L + 2*gains g.graph L ≤
      weighted g.graph (fun x => extra (L x).card) + 38 + 2*(blank L).card := by
  have := gain_through41 long ok g s.le lo
  omega

end Erdos151.MarkSums
