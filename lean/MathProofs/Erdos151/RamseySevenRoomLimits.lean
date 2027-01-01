import MathProofs.Erdos151.RamseyFullSideLimits
import MathProofs.Erdos151.RamseySevenCuts
import MathProofs.Erdos151.RamseySevenRoomFork

/-! Retain the extremal deletions at excess seven and exclude
seven blanks with eighteen private vertices and 43 incidences
at 128 edges. The four tests remain hypotheses. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def sevenRoomLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  fullSideLimits A L m t p s ∧
  (s+2*t+p = 75 → SevenCuts A L) ∧ (m = 256 → t = 7 → p = 18 → s ≠ 43)

def SparseAfterSevenRoom : Prop := SparseWithLayer sevenRoomLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterSevenRoom.reduce (test : SparseAfterSevenRoom) :
    SparseAfterFullSide := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    let g := residual_of_layer ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_,?_⟩)
    · intro excess
      have lo : 254 ≤ mass g.graph univ := by
        have := r.lower
        have := g.mass_eq
        obtain ⟨_,even⟩ := mass_even g.graph univ
        by_contra! small
        exact no_seven126 ok (by omega) excess
      exact seven_cuts ok g lo (g.mass_eq.trans_le r.upper) floor excess
    · intro m t p s
      exact SevenRoom.impossible ok g (g.mass_eq.trans m) t p s

end MarkSums
open MarkSums

theorem bound_from_seven_room_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterSevenRoom)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_full_side_limits G hk n h short (SparseAfterSevenRoom.reduce sparse) first second

end Erdos151
