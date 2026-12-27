import MathProofs.Erdos151.RamseyForkMarks
import MathProofs.Erdos151.RamseyFortyOneTests

/-! Keep the required path and two isolated edges as a hypothesis of
the long test. With two doubles the private count is at most 22. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def forkPass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  fortyOnePass m t p s ∧
    (256 ≤ m → s+2*t+p = 75 → (∃ x, Fork A L x) ∧ (t+p ≤ 25 → p ≤ 22))

def SparseAfterFork : Prop := SparseWithLayer forkPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFork.reduce (test : SparseAfterFork) : SparseAfterFortyOne := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro lo excess
    let g := residual_of_layer ok
    have low : 256 ≤ mass g.graph univ := by rw [g.mass_eq]; exact lo
    have high : mass g.graph univ ≤ 260 := by rw [g.mass_eq]; exact r.upper
    obtain ⟨x,p⟩ := dense_fork ok g floor low high excess
    refine ⟨⟨x,p⟩,?_⟩
    intro few
    have := double_count L
    obtain ⟨d,i,f,j,ne⟩ := one_lt_card.mp (show 1 < (twice L).card by omega)
    exact p.private_limit low ne (mem_filter.mp i).2 (mem_filter.mp j).2

end MarkSums
open MarkSums

theorem bound_from_fork {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterFork)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_forty_one G hk n h short (SparseAfterFork.reduce sparse) first second

end Erdos151
