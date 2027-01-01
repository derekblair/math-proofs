import MathProofs.DyadicRank.StoredFastTile
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The tile allowance at width parameter zero is a constant. Padding to
powers of four contributes at most the factor 4^3, since the exponent
14/5 is below three. -/
namespace DyadicRank.StoredBit

theorem four_pow : (4 : ℝ) ^ DyadicRank.MomentGrid.w ≤ 64 := by
  calc (4 : ℝ) ^ DyadicRank.MomentGrid.w ≤ (4 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by unfold DyadicRank.MomentGrid.w; norm_num)
    _ = 64 := by
        show ((4 : ℝ) : ℝ) ^ ((3 : ℕ) : ℝ) = 64
        rw [Real.rpow_natCast]
        norm_num

theorem gridRate_zero : StoredFast.gridRate 0 ≤ 4 * 64 * 10002 := by
  apply Nat.ceil_le.mpr
  rw [show StoredFast.tileRate 0 = (4 : ℝ) ^ DyadicRank.MomentGrid.w * 10002 by
        norm_num [StoredFast.tileRate],
    show ((4 * 64 * 10002 : ℕ) : ℝ) = 4 * 10002 * 64 by norm_num]
  calc 4 * ((4 : ℝ) ^ DyadicRank.MomentGrid.w * 10002)
      = 4 * 10002 * (4 : ℝ) ^ DyadicRank.MomentGrid.w := by ring
    _ ≤ 4 * 10002 * 64 := mul_le_mul_of_nonneg_left four_pow (by norm_num)

/-- The bound the reserve of Section 585 uses. -/
theorem grid_bound : 2 * (4 * 64 * 10002) = 5121024 := by norm_num

end DyadicRank.StoredBit
