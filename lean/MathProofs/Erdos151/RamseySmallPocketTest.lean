import MathProofs.Erdos151.RamseyBlockTests
import MathProofs.Erdos151.RamseyOppositePockets

/-! Reduce the short-row hypothesis to the two cut checks in §255.
The hypothesis no longer needs the marked graph or the original layer. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen MarkSums

def SmallPocketTest : Prop :=
  ∀ {G : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z : Fin 34},
    PairShape G B z → ¬ SmallPocketCut G B z

set_option synthInstance.maxSize 2048 in
theorem SmallPocketTest.reduce (test : SmallPocketTest) : PairPocketTest := by
  intro X _ _ _ L _ pos _ w five _ _ _ _ _
  cases ok : layerTest 9 6 30 117 130 X L with
  | false => rfl
  | true =>
    have r : ResidualGraph 118 130 X := (residual_of_layer ok).floor
    have h := of_layer r (saturated_relax r ok)
    obtain ⟨_,_,shape,small⟩ := h.opposite_pockets five (short_cross r ok w) pos
    exact (test shape small).elim

theorem bound_from_small_pockets {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : SmallPocketTest) (sparse : SparseAfterBlocks)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_blocks G hk n h (SmallPocketTest.reduce short) sparse first second

end Erdos151
