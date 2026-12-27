import MathProofs.Erdos151.RamseyDeficientBlanks
import MathProofs.Erdos151.RamseySevenLimit

/-! Restrict the two next excess levels in the long-row test. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

def partitionPass (m t p s : ℕ) : Prop :=
  (m = 252 → s+2*t+p = 75 → s = 44 ∨ (s = 43 ∧ t = 7 ∧ p = 18)) ∧
  (m = 254 → s+2*t+p ≠ 76)

theorem partition_pass {A : SimpleGraph Point} {L : Point → Label}
    (h : Rows A L) (floor : 39 ≤ ∑ x, (L x).card) :
    partitionPass (mass A univ) (blank L).card (once L).card (∑ x, (L x).card) :=
  ⟨fun m => TripleBlocks.seven_limit h m,fun m => TripleBlocks.no_eight127 h m floor⟩

def SparseAfterPartitions : Prop :=
  SparseWithMass fun m t p s => deficientPass m t p s ∧ partitionPass m t p s

set_option synthInstance.maxSize 2048 in
theorem SparseAfterPartitions.reduce (test : SparseAfterPartitions) :
    SparseAfterDeficientBlanks := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have fresh := partition_pass (of_layer r ok) floor
    rw [r.mass_eq] at fresh
    exact ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,fresh⟩)

end MarkSums
open MarkSums

theorem bound_from_partitions {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterPartitions)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_deficient_blanks G hk n h short (SparseAfterPartitions.reduce sparse) first second

end Erdos151
