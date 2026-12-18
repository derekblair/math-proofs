import Mathlib

open scoped BigOperators

namespace BalancedNineRankSix

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

/-- The fixed class-zero paired Walsh coefficients, in increasing order of the smaller
member of each xor-61 pair. -/
def q4LastLeft : Fin 64 → ℤ := ![30, -18, -18, -18, -6, -6, -6, -6, -6, -6, -6, -6, -10, 6, 6, 6, -6, -6, -6, -6, -10, 6, 6, 6, -10, 6, 6, 6, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def q4LastRight : Fin 64 → ℤ := ![6, -10, 6, 6, -6, -6, -6, -6, -6, -6, -6, -6, -18, 30, -18, -18, -6, -6, -6, -6, -18, 30, -18, -18, -18, 30, -18, -18, 18, 18, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def q4LastFloor : Fin 64 → ℤ := ![32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]

def pairedCorrection (c : Fin 15) : ℤ := 2 * (c.val : ℤ) - 14
def paletteSign (s : Bool) : ℤ := if s then 1 else -1
def palette (s : Bool) (t : ℤ) : Prop :=
  t = paletteSign s * 6 ∨ t = paletteSign s * (-2) ∨
    t = paletteSign s * (-10) ∨ t = paletteSign s * (-18)
instance (s : Bool) (t : ℤ) : Decidable (palette s t) := by
  unfold palette
  infer_instance

/-- A transverse zero-base Walsh coordinate forces the difference mod four. -/
theorem transverseDifferenceModFour (c d : ℤ) (s : Bool)
    (h : palette s (-3 * (c - d))) : (c - d) % 4 = 2 := by
  cases s <;> simp [palette, paletteSign] at h <;>
    rcases h with h | h | h | h <;> omega

/-- Convert the Walsh coefficient condition into parity of negative counts. -/
theorem transverseNegativeParity (p n q r : ℤ)
    (h : ((p - 2*q) - (n - 2*r)) % 4 = 2) :
    (q - r) % 2 = ((p - n - 2) / 2) % 2 := by
  omega

theorem transverseCountFourteenPhase (n : ℤ) (s : Bool)
    (h : palette s (-3 * (14 - 2*n))) :
    n % 4 = if s then 0 else 2 := by
  cases s <;> simp [palette, paletteSign] at h ⊢ <;>
    rcases h with h | h | h | h <;> omega

theorem q4LastTermBound :
    ∀ (i : Fin 64) (c : Fin 15) (s : Bool),
      palette s (q4LastLeft i - 3 * pairedCorrection c) →
      palette s (q4LastRight i - 3 * pairedCorrection c) →
      q4LastFloor i ≤ pairedCorrection c * pairedCorrection c -
        4 * (paletteSign s * pairedCorrection c) := by
  decide

theorem q4LastFloorTotal : (∑ i : Fin 64, q4LastFloor i) = 512 := by
  decide

/-- Local arithmetic exclusion only, not the reduction from Boolean functions. -/
theorem q4LastModeImpossible (c : Fin 64 → Fin 15) (s : Fin 64 → Bool)
    (left : ∀ i, palette (s i) (q4LastLeft i - 3 * pairedCorrection (c i)))
    (right : ∀ i, palette (s i) (q4LastRight i - 3 * pairedCorrection (c i)))
    (energy : (∑ i, pairedCorrection (c i) * pairedCorrection (c i)) = 896)
    (alignment : (∑ i, paletteSign (s i) * pairedCorrection (c i)) = 112) :
    False := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    q4LastTermBound i (c i) (s i) (left i) (right i))
  rw [q4LastFloorTotal, Finset.sum_sub_distrib, ← Finset.mul_sum, energy, alignment] at h
  norm_num at h

#print axioms q4LastModeImpossible

end BalancedNineRankSix
