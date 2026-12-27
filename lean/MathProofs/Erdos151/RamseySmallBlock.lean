import MathProofs.Erdos151.RamseyTripleClasses
import MathProofs.Erdos151.RamseyFiveTriples

/-! For one to five triples a single line bounds the internal
degree sum. At five the walk bound improves on the triangle bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {U : Finset Point}

theorem small_block (h : Rows A L) (sub : U ⊆ triples L)
    (pos : 0 < U.card) (size : U.card ≤ 5) :
    3 * mass A U + 8 ≤ 8 * U.card := by
  by_cases five : U.card = 5
  · have low (x) (i : x ∈ U) : (neighborsIn A univ x).card ≤ 6 := by
      have := h.degree x
      rw [mem_triple.mp (sub i)] at this
      omega
    have := five_low_mass h.thin five low
    omega
  have cap := LowPairs.mass_bound h.thin.tf U
  have four : U.card ≤ 4 := by omega
  have bound (n m : ℕ) (lo : 0 < n) (hi : n ≤ 4) (le : 2*m ≤ n^2) :
      3*m + 8 ≤ 8*n := by
    interval_cases n <;> norm_num at le ⊢ <;> omega
  exact bound _ _ pos four cap

end Erdos151.MarkSums.TripleBlocks
