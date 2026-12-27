import MathProofs.Erdos151.RamseyForkMarks
import MathProofs.Erdos151.RamseyCenterRows
import MathProofs.Erdos151.RamseyFortyOneTests

/-! With seven triples the dense layers require a path and two
isolated edges. At 127 edges and four doubles there is no isolated
edge and the incidence count is at most 46. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def fourPass (A : SimpleGraph Point) (L : Point → Label) (s : ℕ) : Prop :=
  s ≤ 46 ∧ NoPair A L ∧
    (40 ≤ s → ∃ d ∈ twice L, ¬ (neighborsIn A (triples L) d).Nonempty)

set_option synthInstance.maxSize 2048 in
theorem four_pass {X : Point → Finset Point} {L : Point → Label}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (floor : 39 ≤ ∑ z, (L z).card) (m : mass g.graph univ = 254)
    (excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75)
    (few : (blank L).card + (once L).card ≤ 23) :
    fourPass g.graph L (∑ z, (L z).card) := by
  have p := four_doubles (of_layer g ok) m excess few
  have no : NoPair g.graph L := fun _ i _ j => FourDoubles.no_edge ok g p floor i j
  by_cases high : 40 ≤ ∑ z, (L z).card
  · have bad : ¬ ∀ z, 2 ≤ (L z).card → (neighborsIn g.graph (triples L) z).Nonempty := by
      intro hit
      obtain ⟨_,f⟩ := (split_seven ok g p.size floor hit).fork
      exact p.not_fork f
    obtain ⟨d,fail⟩ := not_forall.mp bad
    have big : 2 ≤ (L d).card := by
      by_contra h
      exact fail (fun u => (h u).elim)
    have miss : ¬ (neighborsIn g.graph (triples L) d).Nonempty := fun h => fail (fun _ => h)
    have two : (L d).card = 2 := by
      by_contra ne
      have three : d ∈ triples L := mem_triple.mpr (by have := p.small d; omega)
      exact p.no_isolate ok no high three miss
    have := p.ceiling no big miss
    exact ⟨by omega,no,fun _ => ⟨d,mem_filter.mpr ⟨mem_univ _,two⟩,miss⟩⟩
  exact ⟨by omega,no,fun h => (high h).elim⟩

def forkPass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  fortyOnePass m t p s ∧
    (256 ≤ m → s+2*t+p = 75 → (∃ x, Fork A L x) ∧ (t+p ≤ 25 → p ≤ 22)) ∧
    (m = 254 → s+2*t+p = 75 → t+p ≤ 23 → fourPass A L s)

def SparseAfterFork : Prop := SparseWithLayer forkPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFork.reduce (test : SparseAfterFork) : SparseAfterFortyOne := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    let g := residual_of_layer ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_,?_⟩)
    · intro lo excess
      have low : 256 ≤ mass g.graph univ := by rw [g.mass_eq]; exact lo
      have high : mass g.graph univ ≤ 260 := by rw [g.mass_eq]; exact r.upper
      obtain ⟨x,p⟩ := dense_fork ok g floor low high excess
      refine ⟨⟨x,p⟩,?_⟩
      intro few
      have := double_count L
      obtain ⟨d,i,f,j,ne⟩ := one_lt_card.mp (show 1 < (twice L).card by omega)
      exact p.private_limit low ne (mem_filter.mp i).2 (mem_filter.mp j).2
    intro m excess few
    exact four_pass ok g floor (g.mass_eq.trans m) excess few

end MarkSums
open MarkSums

theorem bound_from_fork {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterFork)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_forty_one G hk n h short (SparseAfterFork.reduce sparse) first second

end Erdos151
