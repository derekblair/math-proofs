import MathProofs.Erdos151.RamseyMatchingCharge
import MathProofs.Erdos151.RamseySpareTests

/-! At six blanks and 40 incidences at most 20 vertices
are private. Retain the contact and matching bounds at 21
private vertices for the other incidence counts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

namespace MarkSums
open TripleBlocks

def matchingPass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  sparePass A L m t p s ∧ (t = 6 → p = 21 →
    s ≠ 40 ∧ links A (blank L) (supportOf fun z => extra (L z).card) ≤ 4 ∧
    (2 ≤ (twice L).card → ∀ x ∈ triples L, (neighborsIn A (triples L) x).card ≤ 1) ∧
    (3 ≤ (twice L).card → ∀ d ∈ twice L, ∀ f ∈ twice L, d ≠ f → L d ≠ L f))

def SparseAfterMatching : Prop := SparseWithLayer matchingPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterMatching.reduce (test : SparseAfterMatching) : SparseAfterSpare := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro t p
    let g := residual_of_layer ok
    have h : SixBudget g.graph L := ⟨of_layer g ok,covers_blanks ok,t,p⟩
    refine ⟨?_,six_room h ?_,six_matching h,fun many _ i _ j => six_pair_limit h many i j⟩
    · intro s
      have long (a) := (inv.1.1.1.1.1 a).1
      exact (five_matching h s (six_ledger40 long ok g t p s)).impossible
    intro z i
    have : 0 < (L z).card - 1 := (mem_filter.mp i).2
    omega

end MarkSums
open MarkSums

theorem bound_from_matching {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterMatching)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_spare G hk n h short (SparseAfterMatching.reduce sparse) first second

end Erdos151
