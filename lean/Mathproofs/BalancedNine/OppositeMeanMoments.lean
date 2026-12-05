import Mathlib

/-! Arithmetic used by the weighted opposite-mean and occupancy checks.
This file verifies the identities, not the full Boolean-function search. -/
namespace Mathproofs.BalancedNine.OppositeMeanMoments

open scoped BigOperators

/-- Summing the local negative cut counts is summing the selected column weights. -/
theorem weighted_quota {Y X : Type*} (S : Finset Y) (T : Finset X)
    (base : Y → ℤ) (inc : Y → X → ℤ) :
    (∑ y ∈ S, (base y - ∑ x ∈ T, inc y x)) =
      (∑ y ∈ S, base y) - ∑ x ∈ T, ∑ y ∈ S, inc y x := by
  rw [Finset.sum_sub_distrib, Finset.sum_comm]

/-- The centered palette is an affine rescaling of its mean index. -/
theorem accumulated_square {Y : Type*} (S : Finset Y) (j : Y → ℤ) :
    (∑ y ∈ S, (6 - 4 * j y)^2) =
      36 * (S.card : ℤ) - 48 * (∑ y ∈ S, j y) +
        16 * (∑ y ∈ S, (j y)^2) := by
  calc
    _ = ∑ y ∈ S, (36 - 48 * j y + 16 * (j y)^2) := by
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      simp [mul_comm]

def occupies (a : Fin 4) : ℕ := if a.val = 1 ∨ a.val = 2 then 1 else 0

def highBit (negate : Bool) (a b : Fin 4) : ℕ :=
  (((if negate then (a.val : ℤ) - b.val else (b.val : ℤ) - a.val) % 4).toNat) / 2

/-- At summed index two or four either sign of the difference gives the same
support equation. The other summed indices constrain the support without
using its high bit. -/
theorem palette_occupancy :
    ∀ (negate : Bool) (a b : Fin 4),
      let j := a.val + b.val
      let o := occupies a + occupies b
      (j = 0 ∨ j = 6 → o = 0) ∧
      (j = 1 ∨ j = 5 → o = 1) ∧
      (j = 2 ∨ j = 4 → o + highBit negate a b = 2) ∧
      (j = 3 → o = 0 ∨ o = 2) := by decide

#print axioms weighted_quota
#print axioms accumulated_square
#print axioms palette_occupancy

end Mathproofs.BalancedNine.OppositeMeanMoments
