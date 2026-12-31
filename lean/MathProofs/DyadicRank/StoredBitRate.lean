import MathProofs.DyadicRank.StoredUniformHeap
import MathProofs.DyadicRank.StoredBitGrid
import Mathlib.Tactic.Ring

/-! The two rates of the reserve of Section 585. The extra arrays fit a
constant times (p + 1)H², and both orientations of the contraction fit
a constant times (p + 1)H^{p + 2} after the tile allowance of Section
593. -/
namespace DyadicRank.StoredBit
open DyadicRank.StoredUniform (rate extraRate heapRate)
open DyadicRank.StoredFast (gridRate)

theorem rate_bound (p : ℕ) : rate p ≤ 30 * (p + 1) + 2 * (4 * 64 * 10002) := by
  unfold rate
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 gridRate_zero) _

theorem extraRate_bound (p h : ℕ) : extraRate p h ≤ 79 * (p + 1) * (h + 2) ^ 2 := by
  have hH : 1 ≤ h + 2 := by omega
  have hX : 1 ≤ (h + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have f0 : h ≤ (h + 2) ^ 2 :=
    (Nat.le_mul_of_pos_left (h + 2) (by omega)).trans (by omega)
  have f1 : 2 * h ≤ 2 * (h + 2) ^ 2 := Nat.mul_le_mul_left 2 f0
  have f2 : 4 * (h * p * (h + 2)) ≤ 4 * (p * (h + 2) ^ 2) := by
    refine Nat.mul_le_mul_left 4 ?_
    calc h * p * (h + 2) = h * (p * (h + 2)) := by ring
      _ ≤ (h + 2) * (p * (h + 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = p * (h + 2) ^ 2 := by rw [Nat.pow_two]; ring
  have f3 : 28 * (h * p) ≤ 28 * (p * (h + 2) ^ 2) := by
    refine Nat.mul_le_mul_left 28 ?_
    calc h * p ≤ (h + 2) ^ 2 * p := Nat.mul_le_mul_right p f0
      _ = p * (h + 2) ^ 2 := by ring
  have f4 : (24 + 7 * p) + 6 ≤ 37 * (p + 1) * (h + 2) ^ 2 :=
    (show (24 + 7 * p) + 6 ≤ 37 * (p + 1) by omega).trans
      ((Nat.le_mul_of_pos_left (37 * (p + 1)) (by omega)).trans_eq (by ring))
  calc extraRate p h = 10 * (h + 2) ^ 2 + 2 * h + 4 * (h * p * (h + 2)) +
      28 * (h * p) + ((24 + 7 * p) + 6) := by
        show 10 * (h + 2) ^ 2 + 2 * h + 4 * h * p * (h + 2) + 28 * (h * p) + (24 + 7 * p) + 6 = _
        ring
    _ ≤ 10 * (h + 2) ^ 2 + 2 * (h + 2) ^ 2 + 4 * (p * (h + 2) ^ 2) +
      28 * (p * (h + 2) ^ 2) + 37 * (p + 1) * (h + 2) ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) f1) f2) f3) f4
    _ = (49 + 69 * p) * (h + 2) ^ 2 := by ring
    _ ≤ 79 * (p + 1) * (h + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)

theorem heapRate_le (p : ℕ) (hp : 1 ≤ p) (h : ℕ) :
    heapRate p h ≤ 10 ^ 7 * (p + 1) * (h + 2) ^ (p + 2) := by
  have hH : 0 < h + 2 := by omega
  have e1 : extraRate p h ≤ 79 * (p + 1) * (h + 2) ^ (p + 2) :=
    (extraRate_bound p h).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hH (by omega)))
  have h2 : (h + 2) ^ (p + 1) ≤ (h + 2) ^ (p + 2) := Nat.pow_le_pow_right hH (by omega)
  have h3 : 2 * rate p ≤ 60 * (p + 1) + 10242048 := by
    have := Nat.mul_le_mul_left 2 (rate_bound p)
    omega
  have e2 : 2 * h * (h + 2) ^ p * rate p ≤ (h + 2) ^ (p + 2) * (60 * (p + 1) + 10242048) := by
    calc 2 * h * (h + 2) ^ p * rate p = (2 * h) * ((h + 2) ^ p * rate p) := by ring
      _ ≤ (2 * (h + 2)) * ((h + 2) ^ p * rate p) := Nat.mul_le_mul_right _ (by omega)
      _ = (h + 2) ^ (p + 1) * (2 * rate p) := by rw [Nat.pow_succ]; ring
      _ ≤ (h + 2) ^ (p + 2) * (2 * rate p) := Nat.mul_le_mul_right _ h2
      _ ≤ (h + 2) ^ (p + 2) * (60 * (p + 1) + 10242048) := Nat.mul_le_mul_left _ h3
  show extraRate p h + 2 * h * (h + 2) ^ p * rate p ≤ 10 ^ 7 * (p + 1) * (h + 2) ^ (p + 2)
  calc extraRate p h + 2 * h * (h + 2) ^ p * rate p
      ≤ 79 * (p + 1) * (h + 2) ^ (p + 2) + (h + 2) ^ (p + 2) * (60 * (p + 1) + 10242048) :=
      Nat.add_le_add e1 e2
    _ = (h + 2) ^ (p + 2) * (139 * (p + 1) + 10242048) := by ring
    _ ≤ (h + 2) ^ (p + 2) * (10 ^ 7 * (p + 1)) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [show (10 : ℕ) ^ 7 = 10000000 by decide]
        omega
    _ = 10 ^ 7 * (p + 1) * (h + 2) ^ (p + 2) := by ring

end DyadicRank.StoredBit
