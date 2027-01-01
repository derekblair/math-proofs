import MathProofs.Erdos151.RamseyLeafSevenMarks
import MathProofs.Erdos151.RamseyOppositeLimits

/-! At the 126-edge floor the sparse long test needs only excess
at most four. Keep the fifteen-neighbor bound at every edge count. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks WalkDeficit

theorem no_five126 {A : SimpleGraph Point} {L : Point → Label}
    (h : Rows A L) (m : mass A univ = 252) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≠ 73 :=
  fun e => (WalkDeficit.five h m e).impossible

def leafFiveLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  oppositeLimits A L m t p s ∧ (m = 252 → s+2*t+p ≤ 72) ∧
    ∀ x ∈ sixes A, ∀ y ∈ sixes A, ∀ z ∈ sixes A,
      y ∈ dual A univ x → z ∈ dual A univ x → z ∈ dual A univ y →
      15 ≤ (neighborsIn A univ x ∪ neighborsIn A univ y ∪ neighborsIn A univ z).card

def SparseAfterLeafFive : Prop := SparseWithLayer leafFiveLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterLeafFive.reduce (test : SparseAfterLeafFive) : SparseAfterOpposite := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have h := of_layer r ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_,?_⟩)
    · intro m
      have := (previous.1.2.1 m).1
      have := no_five126 h (r.mass_eq.trans m)
      omega
    exact fun _ a _ b _ c => fifteen h.thin a b c

end MarkSums
open MarkSums

theorem bound_from_leaf_five_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterLeafFive)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_opposite_limits G hk n h short (SparseAfterLeafFive.reduce sparse) first second

end Erdos151
