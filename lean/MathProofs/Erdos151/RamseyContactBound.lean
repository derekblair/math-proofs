import MathProofs.Erdos151.RamseyContactPriceEdges
import MathProofs.Erdos151.RamseyPriceBound
import MathProofs.Erdos151.RamseyTallContacts

/-! With six blanks the private groups demand at least twice as many
contacts as private vertices. At forty incidences the triple mass
cannot pay for nineteen private vertices, even with one lost edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.ContactPrices
open Frozen TripleBlocks

variable {L : Point → Label} {X : Point → Finset Point}

set_option synthInstance.maxSize 2048 in
theorem contact_bound (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 252) (s : (∑ x, (L x).card) ≤ 41) :
    103170 + 2078*(blank L).card + 929*(once L).card +
        116*(∑ x ∈ blank L, ∑ y ∈ neighborsIn g.graph univ x, (L y).card) ≤
      3433*(∑ x, (L x).card) + 74*mass g.graph (triples L) := by
  have h := of_layer g ok
  have base : 1038 + 18*(blank L).card + 2*gains g.graph L + 14*mass g.graph univ ≤
      edgeTotal g.graph L + 2*fees g.graph L + 28*(∑ x, (L x).card) := by
    have := gain_fee h
    have := sum_nine_through41 ok g long s
    omega
  have := vertex_sum h m (LocalPrices.covers ok g)
  have := edge_sum h
  omega

private theorem counts {p r w : ℕ} (price : 1161*p ≤ 21682 + 74*w)
    (lower : 16+r ≤ p) (upper : p ≤ 24) (sq : 2*w ≤ r^2) : p ≤ 18 := by
  by_contra! many
  have line : ∀ n ≤ 8, 3 ≤ n → n^2 + 24 ≤ 11*n := by decide +kernel
  have := line (p-16) (by omega) (by omega)
  have := sq.trans (Nat.pow_le_pow_left (show r ≤ p-16 by omega) 2)
  omega

set_option synthInstance.maxSize 2048 in
theorem six_nineteen (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 252) (s : (∑ x, (L x).card) = 40)
    (t : (blank L).card = 6) : (once L).card ≤ 18 := by
  have h := of_layer g ok
  have contacts := full_group_contacts h (covers_blanks ok) (by omega)
  rw [t,show (6 : ℕ) - 4 = 2 by rfl] at contacts
  have price := contact_bound long ok g m (by omega)
  rw [t,s] at price
  have := SixBlanks.count_large h
  have := rounded126 h m
  exact counts (r := (triples L).card) (by omega) (by omega) (by omega)
    (LowPairs.mass_bound h.thin.tf (triples L))

end Erdos151.MarkSums.ContactPrices
