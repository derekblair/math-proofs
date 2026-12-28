import MathProofs.Erdos151.RamseyPriceTests
import MathProofs.Erdos151.RamseyContactBound
import MathProofs.Erdos151.RamseySevenPriceBound
import MathProofs.Erdos151.RamseyFive128

/-! At forty incidences there are at most six blanks at 126 edges.
Six then permit at most eighteen private vertices. At 128 edges
five blanks permit at most twenty-two private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def fortyLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  pricePass A L m t p s ∧
    (m = 252 → s ≤ 41 →
      103170 + 2078*t + 929*p + 116*(∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card) ≤
        3433*s + 74*mass A (triples L)) ∧
    (m = 252 → s = 40 → t ≤ 6 ∧ (t = 6 → p ≤ 18)) ∧
    (m = 256 → s = 40 → t = 5 → p ≤ 22)

def SparseAfterFortyLimits : Prop := SparseWithLayer fortyLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFortyLimits.reduce (test : SparseAfterFortyLimits) : SparseAfterPrices := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    let g := residual_of_layer ok
    have long (a) := (inv.1.1.1.1.1 a).1
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_,?_,?_⟩)
    · intro m s
      exact ContactPrices.contact_bound long ok g (g.mass_eq.trans m) s
    · intro m s
      have edge := g.mass_eq.trans m
      refine ⟨?_,ContactPrices.six_nineteen long ok g edge s⟩
      rcases (previous.2 m s.le).2 s with small|⟨t,p⟩
      · exact small
      exact (SevenPrices.exclude_seven long ok g edge s t p).elim
    intro m s t
    by_contra! large
    have := five_private long ok t
    exact Five128.exclude40 long ok g (g.mass_eq.trans m) t (by omega) s

end MarkSums
open MarkSums

theorem bound_from_forty_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterFortyLimits)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_prices G hk n h short (SparseAfterFortyLimits.reduce sparse) first second

end Erdos151
