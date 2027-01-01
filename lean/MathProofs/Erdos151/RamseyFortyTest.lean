import MathProofs.Erdos151.RamseyForty126
import MathProofs.Erdos151.RamseyFortyBudget

/-! The remaining long-row test can omit the three maximal
singleton counts at 126 edges and forty incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

def SparseAfterFortyCost : Prop :=
  SparseWithMass fun m t p s => fortyPass m t p s ∧ (m = 252 → s = 40 → 2*t+p ≤ 32)

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFortyCost.reduce (test : SparseAfterFortyCost) : SparseAfterForty := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,forty_private long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_forty_cost {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : SmallPocketTest) (sparse : SparseAfterFortyCost)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_forty126 G hk n h short (SparseAfterFortyCost.reduce sparse) first second

end Erdos151
