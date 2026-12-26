import MathProofs.Erdos151.RamseyEightPrivate
import MathProofs.Erdos151.RamseySevenCharge
import MathProofs.Erdos151.RamseySevenCost
import MathProofs.Erdos151.RamseySparseEight

/-! At least seven blanks force forty incidences. The argument concerns
the alternative sparse test and does not assume an exact edge count. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem long40_of_seven (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (t : (blank L).card = 7) : 40 ≤ ∑ x, (L x).card := by
  by_contra! small
  have low := long39 long ok
  have s : (∑ x, (L x).card) = 39 := by omega
  let g := residual_of_layer ok
  have h := of_layer g ok
  have weight : (∑ x, extra (L x).card) = 12 := by rw [extra_weight,s,t]
  have upper := below_seven_charge h weight
  have edge := contact_bound h (covers_blanks ok)
  have fee := charged_fee h
  have lines := sum_nine ok g long s.le
  omega

set_option synthInstance.maxSize 2048 in
theorem long40_of_many (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (t : 7 ≤ (blank L).card) : 40 ≤ ∑ x, (L x).card := by
  have h := of_layer (residual_of_layer ok) ok
  have limit := h.blanks.excludes (ramsey_four _)
  by_cases seven : (blank L).card = 7
  · exact long40_of_seven long ok seven
  exact long40_of_eight long ok (by omega)

def sevenPass (t p s : ℕ) : Prop :=
  (7 ≤ t → 40 ≤ s) ∧ (t = 7 → p ≤ 19) ∧ (t = 8 → p ≤ 16)

def SparseAfterSeven : Prop := SparseWith sevenPass

theorem SparseAfterSeven.reduce (test : SparseAfterSeven) : DeepSparse :=
  SparseWith.reduce (keep := sevenPass) test (by
    intro X L long ok
    have h := of_layer (residual_of_layer ok) ok
    have c := covers_blanks ok
    exact ⟨long40_of_many long ok,h.seven_private c,h.eight_private c⟩)

end MarkSums
open MarkSums

theorem bound_from_sparse_seven {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : OrientedShortFrom 126)
    (sparse : SparseAfterSeven) (first : EndpointTest 131 pairLoad131)
    (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_pair_load_tests G hk n h short (SparseAfterSeven.reduce sparse) first second

end Erdos151
