import MathProofs.Erdos151.RamseyOppositeTransfer
import MathProofs.Erdos151.RamseyOppositeContacts
import MathProofs.Erdos151.RamseyWalkLimits

/-! Retain the five-triple structure in the long test. At six
or more blanks, 44 incidences cannot coexist with excess five.
From seven blanks onward the count of doubles is at most five. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks WalkDeficit

def oppositeLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  walkLimits A L m t p s ∧
  (m = 252 → s+2*t+p = 73 →
    mass A (triples L) = 6 ∧ (∀ x ∈ twice L, (neighborsIn A (triples L) x).Nonempty) ∧
    (∀ K : Label, K.card = 3 → (cls L K).card ≤ 2) ∧
    (∃ K J, HighSix.Tight.Grid L K J ∧ Disjoint (block L K) (block L J) ∧
      SideCover L K J ∧ ((twice L).card ≤ 4 + (HighSix.Full.fit L K ∩ HighSix.Full.fit L J).card ∨
        (s ≤ 43 ∧ (twice L).card ≤ 6 + (HighSix.Full.fit L K ∩ HighSix.Full.fit L J).card ∧
          ((sixes A).card = 5 → s ≤ 41)))) ∧
    (6 ≤ t → s ≤ 43) ∧ (7 ≤ t → Five.ShortPairs L ∧ t+s ≤ 49))

def SparseAfterOpposite : Prop := SparseWithLayer oppositeLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterOpposite.reduce (test : SparseAfterOpposite) : SparseAfterWalks := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro m e
    let g := residual_of_layer ok
    have q := WalkDeficit.five (of_layer g ok) (g.mass_eq.trans m) e
    obtain ⟨K,J,grid,sep⟩ := q.grid
    refine ⟨q.three_edges,fun x i => q.hit x (HighSix.mem_two.mp i),
      fun _ k => q.copies k,⟨K,J,grid,sep,q.cover grid.cover,q.tree_counts grid sep⟩,
      Five.six_blanks ok g q,?_⟩
    intro many
    have short : Five.ShortPairs L := Five.common_three ok g q many
    have := q.double_count
    refine ⟨short,?_⟩
    by_cases high : 42 ≤ ∑ x, (L x).card
    · have := q.five_doubles short high
      omega
    have := q.rows.blanks.excludes (ramsey_four _)
    omega

end MarkSums
open MarkSums

theorem bound_from_opposite_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterOpposite)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_walk_limits G hk n h short (SparseAfterOpposite.reduce sparse) first second

end Erdos151
