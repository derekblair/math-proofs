import MathProofs.Erdos151.RamseyQuadSlots
import MathProofs.Erdos151.RamseyFourBudget
import MathProofs.Erdos151.RamseyPocketGapTest

/-! Exclude the entire four-unit boundary at 126 edges and forty
incidences. Retain the short test and the two endpoint tests. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem forty_slots (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 252) (s : (∑ x, (L x).card) = 40) :
    2*(blank L).card + (once L).card ≤ 31 := by
  by_contra! high
  have full : 2*(blank L).card + (once L).card = 32 := by
    have := forty_private long ok m s
    omega
  let g := residual_of_layer ok
  have h := of_layer g ok
  have c := covers_blanks ok
  have massG := g.mass_eq.trans m
  have lo : 4 ≤ (blank L).card := by have := h.singleton_count; omega
  have hi : (blank L).card ≤ 8 := by have := h.blanks.excludes (ramsey_four _); omega
  have lines := sum_nine_through41 ok g long (by omega)
  have fee := gain_fee h
  have base : 16*(blank L).card + 2*gains g.graph L ≤
      weighted g.graph (fun y => extra (L y).card) + 82 := by
    have := contact_bound h c
    omega
  have small : ∀ x, (L x).card ≤ 3 := by
    apply no_quad_slots h massG s lo hi full base
    intro K four
    have ledger := contact_ledger h
    have := quad_contacts h c lo four
    omega
  exact four_triples_impossible h massG s lo hi full small (forty_weight long ok g massG s lo) base

def SparseAfterSlots : Prop :=
  SparseWithMass fun m t p s => fortyPass m t p s ∧ (m = 252 → s = 40 → 2*t+p ≤ 31)

set_option synthInstance.maxSize 2048 in
theorem SparseAfterSlots.reduce (test : SparseAfterSlots) : SparseAfterFortyCost := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous.1,forty_slots long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_forty_slots {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterSlots)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_pocket_gap G hk n h short (SparseAfterSlots.reduce sparse) first second

end Erdos151
