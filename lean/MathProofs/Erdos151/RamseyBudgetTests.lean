import MathProofs.Erdos151.RamseyActiveInputs
import MathProofs.Erdos151.RamseyEndpointLists

/-! The lower endpoint and both count lists now use the proved inputs
in source. The four remaining tests still concern actual layers. -/
open Finset
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

theorem listed131 (m : (∑ x, (X x).card) = 262) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ at131 :=
  endpoint (e := 131) active_inputs (by decide) complete131 m long ok

theorem listed132 (m : (∑ x, (X x).card) = 264) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ at132 :=
  endpoint (e := 132) active_inputs (by decide) complete132 m long ok

end MarkSums
open MarkSums

theorem bound_from_125_tests {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : OrientedShortFrom 125)
    (sparse : MarkSums.Test 125 130) (first : EndpointTest 131 at131)
    (second : EndpointTest 132 at132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_endpoint_lists G hk n h active_inputs active_inputs short sparse first second

end Erdos151
