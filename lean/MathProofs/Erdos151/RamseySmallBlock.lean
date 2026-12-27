import MathProofs.Erdos151.RamseyTripleClasses
import MathProofs.Erdos151.RamseyFiveTriples

/-! A complementary block on at most five triples has at most as many
edges as vertices. A nonempty block of order at most three saves an edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {U : Finset Point}

theorem small_block (h : Rows A L) (sub : U ⊆ triples L)
    (size : U.card ≤ 5) :
    mass A U ≤ 2 * U.card ∧
    (U.card ≤ 3 → mass A U + 2 ≤ 2 * U.card ∨
      U.card = 0) := by
  by_cases five : U.card = 5
  · have low (x) (i : x ∈ block L K) : (neighborsIn A univ x).card ≤ 6 := by
      have := h.degree x
      rw [mem_triple.mp (sub i)] at this
      omega
    have := five_low_mass h.thin five low
    omega
  have cap := LowPairs.mass_bound h.thin.tf U
  constructor
  · have bound := Nat.mul_le_mul_right U.card (show U.card ≤ 4 by omega)
    rw [pow_two] at cap
    omega
  intro small
  rcases Nat.eq_zero_or_pos U.card with zero|pos
  · exact .inr zero
  have square (n : ℕ) (lo : 0 < n) (hi : n ≤ 3) : n^2 + 3 ≤ 4*n := by
    interval_cases n <;> decide
  have := square _ pos small
  exact .inl (by omega)

end Erdos151.MarkSums.TripleBlocks
