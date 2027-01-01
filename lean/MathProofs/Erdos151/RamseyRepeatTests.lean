import MathProofs.Erdos151.RamseyLeafTests
import MathProofs.Erdos151.RamseyThreeObstruction

/-! Exclude 22 private vertices at five blanks and 39 incidences
throughout the long test. Keep the new restriction on the fork. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

def repeatPass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  leafPass A L m t p s ∧ (t = 5 → s = 39 → p ≤ 21)

def SparseAfterRepeat : Prop := SparseWithLayer repeatPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterRepeat.reduce (test : SparseAfterRepeat) : SparseAfterLeaf := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro t s
    by_contra! many
    have long (a) := (inv.1.1.1.1.1 a).1
    have upper := (private39 long ok s).1 t
    obtain ⟨_,_,p⟩ := three_charges long ok (residual_of_layer ok) t (by omega) s
    exact p.impossible

end MarkSums
open MarkSums

theorem bound_from_repeat {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterRepeat)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_missed G hk n h short
    (SparseAfterLeaf.reduce (SparseAfterRepeat.reduce sparse)) first second

end Erdos151
