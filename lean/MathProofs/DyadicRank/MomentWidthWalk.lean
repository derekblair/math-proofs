import MathProofs.DyadicRank.MomentWidthAux

/-! An integer majorant of the rounded traversal at rank one.
Use the integer exponent only after extracting the common rank scale. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Hier
open MomentGrid (w rate rate_nonneg)

def column (B : ℕ) := 73*4^3*SevenWords.price B+opColumns B

theorem column_bound {b B : ℕ} (hb : b ≤ B) : rate b ≤ column B := by
  have hp : SevenWords.price b ≤ SevenWords.price B := by
    unfold SevenWords.price Bits.productCost
    gcongr
  have ho : opColumns b ≤ opColumns B := by unfold opColumns; gcongr
  have he : (4:ℝ)^w ≤ (4:ℝ)^(3:ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [w])
  unfold rate column
  push_cast
  have ha := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 73)
  norm_num at ha
  exact add_le_add (mul_le_mul ha (Nat.cast_le.mpr hp) (Nat.cast_nonneg _) (by norm_num))
    (Nat.cast_le.mpr ho)

def walk (h j R : ℕ) := j+3+h*(2*(10*j+20)*R^j+3)

theorem walk_bound (j : ℕ) {d h r R : ℕ} (hd : d ≤ h) (hr : 1 ≤ r) (hu : r ≤ R) :
    traversalRate d j r w ≤ walk h j R := by
  have he : exponent j w ≤ j := by
    unfold exponent
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (by norm_num [w]))
  have hp : (r:ℝ)^exponent j w ≤ (R:ℝ)^j := by
    refine (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ r by exact_mod_cast hr) he).trans ?_
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_le_pow_left hu j
  unfold traversalRate walk overhead
  push_cast
  refine add_le_add le_rfl (mul_le_mul (Nat.cast_le.mpr hd) ?_ (by positivity)
    (Nat.cast_nonneg _))
  exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) le_rfl

theorem walk_columns (j : ℕ) {d h r R b B : ℕ} (hd : d ≤ h)
    (hr : 1 ≤ r) (hu : r ≤ R) (hb : b ≤ B) :
    ⌈traversalRate d j r w * rate b⌉₊ ≤ walk h j R * column B := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  exact mul_le_mul (walk_bound j hd hr hu) (column_bound hb) (rate_nonneg b) (Nat.cast_nonneg _)

end DyadicRank.MomentWidth
