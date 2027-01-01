import MathProofs.Erdos151.RamseyPocketGap
import MathProofs.Erdos151.RamseyFortyTest

/-! Keep the nonnegative gaps as explicit premises of both
remaining cut searches. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen MarkSums

def GapPocketTest : Prop :=
  ∀ {G : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z : Fin 34},
    PairShape G B z →
    (∀ K ⊆ B.erase z, K.card = 3 → 48 ≤ mass G (K.biUnion (pocket G B)) +
      4*links G (pairsWithin G B z K) (K.biUnion (pocket G B))) →
    ¬ SmallPocketCut G B z

theorem GapPocketTest.reduce (test : GapPocketTest) : SmallPocketTest := by
  intro G B z shape
  exact test shape (fun _ sub three => shape.triple_gap sub three)

theorem bound_from_pocket_gap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterFortyCost)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_forty_cost G hk n h (GapPocketTest.reduce short) sparse first second

end Erdos151
