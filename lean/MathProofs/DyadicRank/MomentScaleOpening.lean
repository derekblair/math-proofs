import MathProofs.DyadicRank.MomentScaleQuery
import MathProofs.DyadicRank.RamRate

/-! A rank-independent coefficient for the live opening, using the
same multiplier as the field query. The separate opening estimate
in RamRate retains the smaller exponent 9/5. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open MomentGrid (rankScale square_le_scale scale_pos)
variable {r p : ℕ}

theorem growth_scale (hr : 1 ≤ r) (hp : 3 ≤ p) :
    growth r ≤ 4 * rankScale r p := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx : (1:ℝ) ≤ 2*r := by linarith
  have hy : growth r ≤ 4 * r^2 := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine (growth_le r hr).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le hx (show (9/5:ℝ) ≤ 2 by norm_num)).trans_eq ?_
    rw [Real.rpow_two]
    push_cast
    ring
  exact hy.trans (Nat.mul_le_mul_left _ (square_le_scale hr hp))

def openUnit (n b w α : ℕ) :=
  let B := MomentGrid.bits (side n) b
  (n+1)*(liveFixed n B w α + liveLinear n B w α + 4*productUnit n B α)

theorem opening_scale (n b w α : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    opening n b w α r (Nat.clog 2 n) ≤ rankScale r p * openUnit n b w α := by
  let B := MomentGrid.bits (side n) b
  have ht : r ≤ rankScale r p :=
    (show r ≤ r^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hr).trans
      (square_le_scale hr hp)
  have hf := Nat.le_mul_of_pos_left (liveFixed n B w α) (scale_pos hr hp)
  have hl := Nat.mul_le_mul_right (liveLinear n B w α) ht
  have hg := Nat.mul_le_mul_right (productUnit n B α) (growth_scale hr hp)
  refine (opening_rows n b w α r).trans ?_
  refine (Nat.mul_le_mul_left (n+1) (Nat.add_le_add (Nat.add_le_add hf hl) hg)).trans_eq ?_
  dsimp only [openUnit,B]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
