import MathProofs.Erdos151.RamseyLeafCoverage
import MathProofs.Erdos151.RamseyLeafLimits

/-! Remove the last four-double case at 127 edges and excess seven.
The finite row obstruction adds no hypothesis to the four tests. -/
open Finset
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

set_option synthInstance.maxSize 2048 in
theorem no_leaf127 {X : Point → Finset Point} {L : Point → Label}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 254) (t : (blank L).card = 6) (p : (once L).card = 17) :
    (∑ z, (L z).card) ≠ 46 := by
  intro s
  obtain ⟨_,x,a,b,_,_,y,_,z,_,_,rows⟩ := leaf127 ok g m t p s
  exact no_leaf_rows rows

theorem SparseWithoutLeaves.toSixTight (test : SparseWithoutLeaves) : SparseAfterSixTight :=
  SparseAfterLeaves.reduce (SparseWithoutLeaves.reduce test no_leaf_rows)

end MarkSums
open MarkSums

theorem bound_from_leaf_exclusion {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseWithoutLeaves)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_six_tight_limits G hk n h short (SparseWithoutLeaves.toSixTight sparse) first second

end Erdos151
