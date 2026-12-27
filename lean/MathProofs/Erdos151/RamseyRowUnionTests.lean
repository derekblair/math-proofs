import MathProofs.Erdos151.RamseyNoSeven126
import MathProofs.Erdos151.RamseyFullBlankDeficit

/-! At 126 edges retain at most six units of excess. Through 128
edges the four-blank case at 39 incidences needs a nonfull group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

def rowUnionPass (m t p s : ℕ) : Prop :=
  deficientPass m t p s ∧ (t = 8 → p ≤ 15) ∧ (m = 254 → s+2*t+p ≠ 76) ∧
    (m = 252 → s+2*t+p ≤ 74) ∧ (m ≤ 256 → s = 39 → t = 4 → p ≤ 23)

def SparseAfterRowUnions : Prop := SparseWithMass rowUnionPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterRowUnions.reduce (test : SparseAfterRowUnions) :
    SparseAfterBlankPartitions := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    obtain ⟨⟨old,part⟩,groups⟩ := previous
    refine ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨old,groups.1,part.2,?_,four_full39 long ok⟩)
    intro m
    have forty : fortyPass (∑ x, (X x).card) (blank L).card (once L).card
        (∑ x, (L x).card) := old.1.1.1
    have high := (forty.1.2 m).2
    have no_eight : (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≠ 76 :=
      fun eq => forty.2 (.inl ⟨m,eq⟩)
    have no_seven : (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≠ 75 :=
      TripleBlocks.no_seven126 ok m
    omega

end MarkSums
open MarkSums

theorem bound_from_row_unions {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterRowUnions)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_blank_partitions G hk n h short (SparseAfterRowUnions.reduce sparse) first second

end Erdos151
