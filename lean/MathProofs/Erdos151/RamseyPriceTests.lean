import MathProofs.Erdos151.RamseyPriceBound
import MathProofs.Erdos151.RamseyPlaceTests

/-! Preserve the triple mass bound through 41 incidences at 126 edges.
At forty incidences seven blanks force exactly fourteen private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def pricePass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  placePass A L m t p s ∧ (m = 252 → s ≤ 41 →
    96074 + 1479*t + 312*p ≤ 2777*s + 68*mass A (triples L) ∧
    (s = 40 → t ≤ 6 ∨ t = 7 ∧ p = 14))

def SparseAfterPrices : Prop := SparseWithLayer pricePass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterPrices.reduce (test : SparseAfterPrices) : SparseAfterPlaces := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro m s
    let g := residual_of_layer ok
    have long (a) := (inv.1.1.1.1.1 a).1
    have edge := g.mass_eq.trans m
    have bound := LocalPrices.price_bound long ok g edge s
    exact ⟨bound,fun forty => LocalPrices.forty (of_layer g ok) edge forty bound⟩

end MarkSums
open MarkSums

theorem bound_from_prices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterPrices)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_places G hk n h short (SparseAfterPrices.reduce sparse) first second

end Erdos151
