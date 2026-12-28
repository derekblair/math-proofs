import MathProofs.Erdos151.RamseyPriceEdges
import MathProofs.Erdos151.RamseyTallPairs
import MathProofs.Erdos151.RamseyRounded
import MathProofs.Erdos151.RamseySixEquality
import MathProofs.Erdos151.RamseyLowPairs

/-! The local prices eliminate the gain term in the long-row bound.
At forty incidences only the mass on triples can pay for extra blanks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.LocalPrices
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

set_option synthInstance.maxSize 2048 in
theorem price_bound (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 252) (s : (∑ x, (L x).card) ≤ 41) :
    96074 + 1479*(blank L).card + 312*(once L).card ≤
      2777*(∑ x, (L x).card) + 68*mass g.graph (triples L) := by
  have h := of_layer g ok
  have base : 1038 + 18*(blank L).card + 2*gains g.graph L + 14*mass g.graph univ ≤
      edgeTotal g.graph L + 2*fees g.graph L + 28*(∑ x, (L x).card) := by
    have := gain_fee h
    have := sum_nine_through41 ok g long s
    omega
  have := vertex_sum h m (covers ok g)
  have := edge_sum h
  omega

private theorem counts {t p r w : ℕ}
    (price : 96074 + 1479*t + 312*p ≤ 2777*40 + 68*w)
    (lower : 28 + r ≤ 2*t+p) (upper : 2*t+p ≤ 36) (sq : 2*w ≤ r^2) :
    t ≤ 6 ∨ t = 7 ∧ p = 14 := by
  by_cases small : r ≤ 1
  · interval_cases r <;> norm_num at sq <;> omega
  have line : ∀ n ≤ 8, 2 ≤ n → n^2 + 16 ≤ 10*n := by decide +kernel
  have := line r (by omega) (by omega)
  omega

theorem forty (h : Rows A L) (m : mass A univ = 252) (s : (∑ x, (L x).card) = 40)
    (price : 96074 + 1479*(blank L).card + 312*(once L).card ≤
      2777*(∑ x, (L x).card) + 68*mass A (triples L)) :
    (blank L).card ≤ 6 ∨ (blank L).card = 7 ∧ (once L).card = 14 := by
  rw [s] at price
  have := SixBlanks.count_large h
  have := rounded126 h m
  exact counts (r := (triples L).card) price (by omega) (by omega)
    (LowPairs.mass_bound h.thin.tf (triples L))

end Erdos151.MarkSums.LocalPrices
