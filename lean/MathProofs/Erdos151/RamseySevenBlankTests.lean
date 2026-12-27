import MathProofs.Erdos151.RamseyRowUnionTests
import MathProofs.Erdos151.RamseySevenEighteen

/-! Reduce the long-row test at seven blanks by one private count,
with no change to the two endpoint tests or the short rows. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

def SparseAfterSevenBlanks : Prop :=
  SparseWithMass fun m t p s => rowUnionPass m t p s ∧ (t = 7 → p ≤ 18)

set_option synthInstance.maxSize 2048 in
theorem SparseAfterSevenBlanks.reduce (test : SparseAfterSevenBlanks) :
    SparseAfterRowUnions := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have fresh := SevenBlanks.seven_eighteen (of_layer (residual_of_layer ok) ok) (covers_blanks ok)
    exact ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,fresh⟩)

end MarkSums
open MarkSums

theorem bound_from_seven_blanks {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterSevenBlanks)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_row_unions G hk n h short (SparseAfterSevenBlanks.reduce sparse) first second

end Erdos151
