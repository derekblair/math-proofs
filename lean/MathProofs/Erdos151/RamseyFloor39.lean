import MathProofs.Erdos151.RamseySingleTriple
import MathProofs.Erdos151.RamseySparseDeficit

/-! At 126 edges and 39 incidences every positive label is a double.
The deletion budget first allows at most one triple. A walk count
on the support then rules out that triple as well. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

private theorem at_most_one {t p a w : ℕ} (lo : 3 ≤ t) (hi : t ≤ 6)
    (fee : 7*t + 5*p ≤ a + 127) (lower : 16*t + 2*a ≤ w + 52)
    (upper : 2*w ≤ (5+t)^2) : 2*t+p ≤ 30 := by
  interval_cases t <;> norm_num at * <;> omega

set_option maxHeartbeats 800000 in
private theorem not_one {t p a w u Q b : ℕ} (lo : 3 ≤ t) (hi : t ≤ 6)
    (one : 2*t+p = 30) (size : u = 34-(t+p))
    (fee : 7*t + 5*p ≤ a + 127) (lower : 16*t + 2*a ≤ w + 52)
    (blanks : 36*t + 4*a ≤ 2*w + 104 + t^2) (upper : 2*w ≤ (5+t)^2)
    (cost : 60 + 3*Q + 2*b ≤ a + 9*u)
    (first : 7*u ≤ 18 + 5*Q) (second : 4*u + 3 ≤ 18 + 2*Q + 3*b)
    (walk : 8*w + 9*Q ≤ 20*u + 2*(u*Q) + 89) : False := by
  have eq : u = t+4 := by omega
  rw [eq] at cost first second walk
  interval_cases t <;> norm_num at *
  · omega
  · by_cases free : b = 0 <;> omega
  · by_cases low : Q ≤ 9 <;> omega
  · omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem floor39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 252) (s : (∑ x, (L x).card) = 39) :
    2*(blank L).card + (once L).card = 29 := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have count := h.singleton_count
  have lo : 3 ≤ (blank L).card := by omega
  have hi : (blank L).card ≤ 6 := by
    by_contra! many
    have := long40_of_many long ok many
    omega
  have massG := g.mass_eq.trans m
  have fee := gain126 h massG s
  have lines := sum_nine ok g long s.le
  have gainBound := gain_fee h
  let w := weighted g.graph (fun x => extra (L x).card)
  have lower : 16*(blank L).card + 2*gains g.graph L ≤ w + 52 := by
    have := contact_bound h (covers_blanks ok)
    unfold w
    omega
  have upper : 2*w ≤ (5+(blank L).card)^2 := by
    have := weighted_bound h.thin.tf (fun x => extra (L x).card)
    rw [extra_weight,show (∑ x, (L x).card) + (blank L).card - 34 =
      5 + (blank L).card by omega] at this
    exact this
  have bound := at_most_one lo hi fee lower upper
  by_contra ne
  have one : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 69 := by omega
  have blanks : 36*(blank L).card + 4*gains g.graph L ≤ 2*w + 104 + (blank L).card^2 := by
    have small := weighted_bound h.thin.tf (fun x => zeroWt (L x).card)
    rw [empty_weight] at small
    have := edge_bound h
    unfold w
    omega
  obtain ⟨cost,first,second⟩ := positive_budget h massG one
  exact not_one lo hi (by omega) (LowPairs.extra_support L) fee lower blanks upper
    cost first second (single_triple_walk h one)

theorem floor39_labels (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 252) (s : (∑ x, (L x).card) = 39) :
    ∀ x, (L x).card ≤ 2 := by
  have := floor39 long ok m s
  exact small_labels (by omega)

def SparseAfterFloor39 : Prop :=
  SparseWithMass fun m t p s => deficitPass m t p s ∧ (m = 252 → s = 39 → 2*t+p = 29)

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFloor39.reduce (test : SparseAfterFloor39) : SparseAfterDeficit := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,floor39 long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_floor39 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : OrientedShortFrom 126)
    (sparse : SparseAfterFloor39) (first : EndpointTest 131 pairLoad131)
    (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_sparse_deficit G hk n h short (SparseAfterFloor39.reduce sparse) first second

end Erdos151
