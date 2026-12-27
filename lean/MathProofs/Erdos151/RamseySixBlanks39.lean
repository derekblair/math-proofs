import MathProofs.Erdos151.RamseyFortySlots
import MathProofs.Erdos151.RamseyPrivate39
import MathProofs.Erdos151.RamseyRepeatCharge
import MathProofs.Erdos151.RamseyTwoTriples

/-! At 39 incidences and six blanks at most eighteen vertices are
private, independently of the number of residual edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label} {A : SimpleGraph Point}

private theorem no_quad_at_eleven (h : Rows A L) (p : (once L).card = 19)
    (weight : (∑ v, extra (L v).card) = 11)
    (base : 46 + 4*(∑ v, extraCost A L v) ≤ weighted A (fun v => extra (L v).card)) :
    ∀ x, (L x).card ≤ 3 := by
  intro x
  by_contra! big
  have four : (L x).card = 4 := by
    have := h.degree x
    have := min_five h.thin x
    omega
  have cost := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have val : extraCost A L x = 3 := by rw [extraCost,surcharge,four,if_pos rfl]
  obtain ⟨n,slots,cap⟩ := quad_weight h four
  have priv := private_bound h (L x)
  rw [four] at priv
  rw [weight] at cap
  omega

/-- The same weight inequality applies at every private count. -/
set_option synthInstance.maxSize 2048 in
theorem six_ledger (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (s : (∑ x, (L x).card) = 39) (t : (blank L).card = 6) :
    8 + (∑ a, links g.graph (blank L) (row L a)) + blankLoad g.graph L +
      4*(∑ v, extraCost g.graph L v) ≤ weighted g.graph (fun v => extra (L v).card) := by
  have h := of_layer g ok
  have := loaded_ledger h
  have := charged_fee h
  have := sum_nine ok g long s.le
  omega

set_option synthInstance.maxSize 2048 in
theorem six_blanks39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (s : (∑ x, (L x).card) = 39) (t : (blank L).card = 6) :
    (once L).card ≤ 18 := by
  by_contra! high
  have p : (once L).card = 19 := by
    have := (private39 long ok s).2 t
    omega
  let g := residual_of_layer ok
  have h := of_layer g ok
  have c := covers_blanks ok
  have weight : (∑ v, extra (L v).card) = 11 := by rw [extra_weight,s,t]
  have size : (supportOf fun v => extra (L v).card).card = 9 := by
    rw [LowPairs.extra_support,t,p]
  have charge := six_ledger long ok g s t
  have base : 46 + 4*(∑ v, extraCost g.graph L v) ≤ weighted g.graph (fun v => extra (L v).card) := by
    have contacts := full_group_contacts h c (by omega)
    rw [← row_contacts,t,p] at contacts
    omega
  refine two_triples_impossible h p (no_quad_at_eleven h p weight base) size weight base ?_
  intro u v ne two same
  have := repeat_charge h c t p ne two same
  omega

def SparseAfterSixBlanks : Prop :=
  SparseWithMass fun m t p s =>
    (fortyPass m t p s ∧ (m = 252 → s = 40 → 2*t+p ≤ 31)) ∧ (s = 39 → t = 6 → p ≤ 18)

set_option synthInstance.maxSize 2048 in
theorem SparseAfterSixBlanks.reduce (test : SparseAfterSixBlanks) : SparseAfterSlots := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,six_blanks39 long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_six_blanks {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterSixBlanks)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_forty_slots G hk n h short (SparseAfterSixBlanks.reduce sparse) first second

end Erdos151
