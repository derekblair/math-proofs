import MathProofs.Erdos151.RamseyPocketTests
import MathProofs.Erdos151.RamseyPocketPairs
import MathProofs.Erdos151.RamseyTripleBlocks

/-! Supply the six pair vertices to the short-row test and exclude
three extremal excesses from the long-row test. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen MarkSums

def PairPocketTest : Prop :=
  ∀ (X : Fin 34 → Finset (Fin 34)) (r : ResidualGraph 126 130 X), ¬ Contains34 X →
    ColorableNeeds 6 X → ∀ L : Fin 34 → Finset (Fin 6), ShortRows L →
      (∀ x, 0 < (L x).card) → Set.InjOn L ↑(nonprivate L) →
      ∀ w, (row L w).card = 5 → Four L w →
        38 ≤ ∑ z ∈ row L w, (X z).card → Oriented X L w →
          ShortShape r.graph (row L w) →
          (∀ z ∈ row L w, SevenCut r.graph (row L w) z → PairShape r.graph (row L w) z) →
          layerTest 9 6 30 117 130 X L = false

set_option synthInstance.maxSize 2048 in
theorem PairPocketTest.reduce (test : PairPocketTest) : PocketTest := by
  intro X r out c L data pos inj w five patt high orient shape
  cases ok : layerTest 9 6 30 117 130 X L with
  | false => rfl
  | true =>
    have low : ResidualGraph 118 130 X := (residual_of_layer ok).floor
    have h := of_layer low (saturated_relax low ok)
    have pairs (z) (m : z ∈ row L w) (cut : SevenCut r.graph (row L w) z) :
        PairShape r.graph (row L w) z :=
      cut.pair_shape h.thin (h.row_ind w) five (short_cross low ok w) m
    exact ok.symm.trans (test X r out c L data pos inj w five patt high orient shape pairs)

namespace MarkSums

def SparseAfterBlocks : Prop :=
  SparseWithMass fun m t p s =>
    ((deficitPass m t p s ∧ (m = 252 → s = 39 → 2*t+p = 29)) ∧
      (m = 252 → s+2*t+p ≤ 76)) ∧ ¬ TripleBlocks.Extreme m t p s

set_option synthInstance.maxSize 2048 in
theorem SparseAfterBlocks.reduce (test : SparseAfterBlocks) : SparseAfterRounding := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have exc := TripleBlocks.not_extreme (of_layer r ok)
    rw [r.mass_eq] at exc
    exact ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,exc⟩)

end MarkSums

theorem bound_from_blocks {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : PairPocketTest)
    (sparse : SparseAfterBlocks) (first : EndpointTest 131 pairLoad131)
    (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_pockets G hk n h short.reduce (SparseAfterBlocks.reduce sparse) first second

end Erdos151
