import MathProofs.Erdos151.RamseyElevenCut
import MathProofs.Erdos151.RamseyForkTests

/-! At 127 edges and seven excess marks the four-double branch
requires six blanks, seventeen private vertices and the eleven-cut. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def missedPass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  forkPass A L m t p s ∧
    (m = 254 → s+2*t+p = 75 → t+p ≤ 23 →
      t = 6 ∧ p = 17 ∧ s = 46 ∧ ElevenCut A L)

def SparseAfterMissed : Prop := SparseWithLayer missedPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterMissed.reduce (test : SparseAfterMissed) : SparseAfterFork := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro m excess few
    let g := residual_of_layer ok
    have edge := g.mass_eq.trans m
    have dense := (of_layer g ok).budget
    have tight : 306 ≤ mass g.graph univ + (∑ z, (L z).card) + (blank L).card := by omega
    have := inv.1.1.1.1.2.1
    have high : 40 ≤ ∑ z, (L z).card := by omega
    obtain ⟨ceiling,no,miss⟩ := previous.2.2 m excess few
    obtain ⟨x,i,absent⟩ := miss high
    have data := four_doubles (of_layer g ok) edge excess few
    obtain ⟨a,b,p⟩ := data.missed_pair ok no high (x := x) (mem_filter.mp i).2 absent
    obtain ⟨s,cut⟩ := p.eleven ok g edge ceiling tight
    exact ⟨by omega,by omega,s,cut⟩

end MarkSums
open MarkSums

theorem bound_from_missed {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterMissed)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_fork G hk n h short (SparseAfterMissed.reduce sparse) first second

end Erdos151
