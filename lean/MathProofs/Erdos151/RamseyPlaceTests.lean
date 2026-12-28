import MathProofs.Erdos151.RamseySixRestorations
import MathProofs.Erdos151.RamseySevenDense
import MathProofs.Erdos151.RamseyMatchingTests

/-! At six blanks and 21 private vertices exclude 41 incidences
at 127 edges and 42 incidences from 128 edges on. Retain the
geometry of the two possible free blanks for subsequent tests. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks SixBlanks

def placePass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  matchingPass A L m t p s ∧ (t = 6 → p = 21 →
    (freeBlanks A L).card ≤ 2 ∧
    (∀ x ∈ freeBlanks A L, ∀ y ∈ freeBlanks A L, x ≠ y → A.Adj x y) ∧
    (∀ x, 2 ≤ (L x).card → (neighborsIn A (blank L) x).card ≤ 1) ∧
    (∀ d ∈ twice L, ∀ f ∈ twice L, d ≠ f → L d ≠ L f) ∧
    (∀ x ∈ triples L, (neighborsIn A (triples L) x).card ≤ 1) ∧
    (m = 254 → s ≠ 41) ∧
    (256 ≤ m → s ≠ 42 ∧ (s = 41 → (quads L).card = 0)))

def SparseAfterPlaces : Prop := SparseWithLayer placePass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterPlaces.reduce (test : SparseAfterPlaces) : SparseAfterMatching := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro t p
    let g := residual_of_layer ok
    have h : SixBudget g.graph L := ⟨of_layer g ok,covers_blanks ok,t,p⟩
    refine ⟨free_limit h,fun _ i _ j => free_edge h i j,fun _ big => single_hit h big,
      fun _ i _ j => SixBlanks.distinct h i j,triple_limit h,?_,?_⟩
    · intro m s
      have long (a) := (inv.1.1.1.1.1 a).1
      exact exclude41 long ok g h (g.mass_eq.trans m) s
    intro lo
    have low : 256 ≤ mass g.graph univ := by rw [g.mass_eq]; exact lo
    have high : mass g.graph univ ≤ 260 := by rw [g.mass_eq]; exact r.upper
    constructor
    · intro s
      obtain ⟨x,f⟩ := dense_fork ok g floor low high (by omega)
      have := triple_limit h x f.center
      have := f.degree
      omega
    intro s
    by_contra! pos
    obtain ⟨x,i⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
    have := quad_limit h i
    have := quad_shortfall h.toRows i
    omega

end MarkSums
open MarkSums

theorem bound_from_places {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterPlaces)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_matching G hk n h short (SparseAfterPlaces.reduce sparse) first second

end Erdos151
