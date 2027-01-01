import MathProofs.Erdos151.RamseyPartitionTests
import MathProofs.Erdos151.RamseySharedSides
import MathProofs.Erdos151.RamseyTightSeven
import MathProofs.Erdos151.RamseyEightDoubles

/-! At eight blanks allow at most fifteen private vertices.
At 126 edges and excess seven retain just four combinations. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

def blankPartitionPass (m t p s : ℕ) : Prop :=
  (t = 8 → p ≤ 15) ∧ (m = 252 → s+2*t+p = 75 → s = 44 ∧ 5 ≤ t)

theorem blank_partition_pass {A : SimpleGraph Point} {L : Point → Label}
    (h : Rows A L) (c : CoversBlanks A L) (lower : 252 ≤ mass A univ) :
    blankPartitionPass (mass A univ) (blank L).card (once L).card (∑ x, (L x).card) := by
  refine ⟨EightBlanks.eight_fifteen h c lower,?_⟩
  intro m total
  have limit := (TripleBlocks.seven_excess h m total).private_limit h
  rcases TripleBlocks.seven_limit h m total with s|⟨s,t,p⟩
  · omega
  exact (TripleBlocks.no_tight_seven h m t p s).elim

def SparseAfterBlankPartitions : Prop :=
  SparseWithMass fun m t p s =>
    (deficientPass m t p s ∧ partitionPass m t p s) ∧ blankPartitionPass m t p s

set_option synthInstance.maxSize 2048 in
theorem SparseAfterBlankPartitions.reduce (test : SparseAfterBlankPartitions) :
    SparseAfterPartitions := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have fresh := blank_partition_pass (of_layer r ok) (covers_blanks ok)
      (by rw [r.mass_eq]; exact r.lower)
    rw [r.mass_eq] at fresh
    exact ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,fresh⟩)

end MarkSums
open MarkSums

theorem bound_from_blank_partitions {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterBlankPartitions)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_partitions G hk n h short (SparseAfterBlankPartitions.reduce sparse) first second

end Erdos151
