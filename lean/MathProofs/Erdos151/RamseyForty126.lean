import MathProofs.Erdos151.RamseyDoubleWalk
import MathProofs.Erdos151.RamseySmallPocketTest

/-! At the 126-edge floor even the four remaining 39-incidence
cases fail. All positive labels would be doubles, and their internal
degree sum cannot meet both the restoration and deletion bounds. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem long40_at126 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 252) : 40 ≤ ∑ x, (L x).card := by
  by_contra! few
  have s : (∑ x, (L x).card) = 39 := by have := long39 long ok; omega
  let g := residual_of_layer ok
  have h := of_layer g ok
  have massG := g.mass_eq.trans m
  have count := floor39 long ok m s
  have small := floor39_labels long ok m s
  let w := fun x => extra (L x).card
  let U := supportOf w
  have lo : 3 ≤ (blank L).card := by have := h.singleton_count; omega
  have hi : (blank L).card ≤ 6 := by
    by_contra! many
    have := long40_of_many long ok many
    omega
  have size : U.card = 5 + (blank L).card := by
    have eq : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
    omega
  have two (x) (i : x ∈ U) : (L x).card = 2 := by
    have pos : 0 < (L x).card - 1 := (mem_filter.mp i).2
    have := small x
    omega
  have low (x) (i : x ∈ U) : (neighborsIn g.graph univ x).card ≤ 7 := by
    have := h.degree x
    rw [two x i] at this
    omega
  have out (x) (i : x ∉ U) : (L x).card ≤ 1 := by
    by_contra! big
    exact i (mem_filter.mpr ⟨mem_univ _,show 0 < (L x).card - 1 by omega⟩)
  have unit (x) (i : x ∈ U) : w x = 1 := by
    change (L x).card - 1 = 1
    rw [two x i]
  have eq : weighted g.graph (fun x => extra (L x).card) = mass g.graph U :=
    (Heavy.restrict_total g.graph w).symm.trans
      (LowPairs.unit_total (A := g.graph) (D := U) (w := w) unit)
  have lines := sum_nine ok g long s.le
  have fee := gain_fee h
  apply doubles_impossible h massG lo hi size low out
  · have := contact_bound h (covers_blanks ok)
    omega
  have z := weighted_bound h.thin.tf (fun x => zeroWt (L x).card)
  rw [empty_weight] at z
  have := edge_bound h
  omega

def fortyPass (m t p s : ℕ) : Prop :=
  (deficitPass m t p s ∧ (m = 252 → 40 ≤ s ∧ s+2*t+p ≤ 76)) ∧
    ¬ TripleBlocks.Extreme m t p s

def SparseAfterForty : Prop := SparseWithMass fortyPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterForty.reduce (test : SparseAfterForty) : SparseAfterBlocks := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨⟨previous.1.1.1,fun m => ⟨long40_at126 long ok m,previous.1.2 m⟩⟩,previous.2⟩)

end MarkSums
open MarkSums

theorem bound_from_forty126 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : SmallPocketTest) (sparse : SparseAfterForty)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_small_pockets G hk n h short (SparseAfterForty.reduce sparse) first second

end Erdos151
