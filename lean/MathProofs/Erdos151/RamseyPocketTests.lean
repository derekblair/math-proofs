import MathProofs.Erdos151.RamseyRounded
import MathProofs.Erdos151.RamseyShortPockets

/-! Narrow both alternatives below 131 edges. The external
enumeration of the four remaining centers is separate. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen MarkSums

def PocketTest : Prop :=
  ∀ (X : Fin 34 → Finset (Fin 34)) (r : ResidualGraph 126 130 X), ¬ Contains34 X →
    ColorableNeeds 6 X → ∀ L : Fin 34 → Finset (Fin 6), ShortRows L →
      (∀ x, 0 < (L x).card) → Set.InjOn L ↑(nonprivate L) →
      ∀ w, (row L w).card = 5 → Four L w →
        38 ≤ ∑ z ∈ row L w, (X z).card → Oriented X L w →
          ShortShape r.graph (row L w) → layerTest 9 6 30 117 130 X L = false

set_option synthInstance.maxSize 2048 in
theorem PocketTest.reduce (test : PocketTest) : OrientedShortFrom 126 := by
  intro X r out c L data pos inj w five patt high orient
  cases ok : layerTest 9 6 30 117 130 X L with
  | false => rfl
  | true =>
    have low : ResidualGraph 118 130 X := (residual_of_layer ok).floor
    have h := of_layer low (saturated_relax low ok)
    have shape := h.short_shape five (short_cross low ok w)
    exact ok.symm.trans (test X r out c L data pos inj w five patt high orient shape)

theorem bound_from_pockets {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : PocketTest)
    (sparse : SparseAfterRounding) (first : EndpointTest 131 pairLoad131)
    (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_floor39 G hk n h short.reduce (SparseAfterRounding.reduce sparse) first second

end Erdos151
