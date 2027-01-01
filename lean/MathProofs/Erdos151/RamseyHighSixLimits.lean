import MathProofs.Erdos151.RamseyHighSixEdge

/-! At 126 edges retain the six-triple profile for tight excess six
and exclude the full rows. All four finite tests remain hypotheses. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

theorem HighSix.Full.impossible {A : SimpleGraph Point} {L : Point → Label}
    (p : HighSix.Full A L) (singles : (once L).card = 14) : False := by
  obtain ⟨z,m,big⟩ := p.large_block singles
  have k := mem_triple.mp m
  rcases p.shapes k big with ⟨four,a,b⟩|⟨six,two⟩
  · have size : (triples L \ block L (L z)).card = 2 := by
      rw [card_sdiff_of_subset (block_sub k),p.six,four]
    obtain ⟨x,y,ne,rest⟩ := card_eq_two.mp size
    by_cases e : A.Adj x y
    · exact p.edge k a b rest e
    exact p.isolated k a b rest ne e
  exact p.no_one k six two

def highSixLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  sevenRoomLimits A L m t p s ∧
  (m = 252 → s+t = 54 → s+2*t+p = 74 → HighSix.Profile A L ∧ s ≠ 48)

def SparseAfterHighSix : Prop := SparseWithLayer highSixLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterHighSix.reduce (test : SparseAfterHighSix) :
    SparseAfterSevenRoom := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    let g := residual_of_layer ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro m tight six
    have p := HighSix.profile (of_layer g ok) (g.mass_eq.trans m) tight six
    refine ⟨p,fun full => ?_⟩
    exact HighSix.Full.impossible ⟨p,full⟩ (by omega)

end MarkSums
open MarkSums

theorem bound_from_high_six_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterHighSix)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_seven_room_limits G hk n h short (SparseAfterHighSix.reduce sparse) first second

end Erdos151
