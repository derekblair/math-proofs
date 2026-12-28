import MathProofs.DyadicRank.StoredFastPower
import MathProofs.DyadicRank.StoredFastGrid

/-! Padding to powers of four contributes one factor of 4^w.
The extra zero key in a grid is charged outside the tile count. -/
noncomputable section
namespace DyadicRank.StoredFast
open MomentGrid (w rankScale)
open SevenWords (gridColumns grid_bound)
variable {d p R S : ℕ}

def tileRate (b : ℕ) := (4:ℝ)^w * (10000*(b+1)+2)
def gridRate (b : ℕ) := ⌈4*tileRate b⌉₊

theorem tile_bound (b : ℕ) (hd : 0 < d) :
    ((48^Nat.clog 4 d*(10000*(b+1))+d^2*(2*(0+1)) : ℕ) : ℝ) ≤ tileRate b*(d:ℝ)^w := by
  let m := Nat.clog 4 d
  have hs : d^2 ≤ 48^m := by
    calc
      _ ≤ (4^m)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) d) _
      _ = 16^m := by rw [← pow_mul,mul_comm m,pow_mul,show (4:ℕ)^2 = 16 by decide]
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  have hu : (4:ℝ)^m ≤ 4*d := by
    suffices (4:ℕ)^m ≤ 4*d by exact_mod_cast this
    unfold m
    rcases Nat.eq_or_lt_of_le (show 1 ≤ d from hd) with rfl | h
    · simp
    · have h₁ := Nat.pow_pred_clog_lt_self (by decide : 1 < 4) h
      have h₂ := Nat.clog_pos (by decide : 1 < 4) h
      rw [← Nat.succ_pred_eq_of_pos h₂,pow_succ]
      omega
  have hc : 48^m*(10000*(b+1))+d^2*(2*(0+1)) ≤ 48^m*(10000*(b+1)+2) := by
    rw [Nat.mul_add (48^m) (10000*(b+1))]
    omega
  have hw : 0 ≤ w := by norm_num [w]
  have h48 := Rank48.exponent.1
  change (48:ℝ) ≤ (4:ℝ)^w at h48
  calc
    _ ≤ (48:ℝ)^m*(10000*(b+1)+2) := by exact_mod_cast hc
    _ ≤ ((4:ℝ)^w)^m*(10000*(b+1)+2) := by gcongr
    _ = ((4:ℝ)^m)^w*(10000*(b+1)+2) := by
      rw [← Real.rpow_mul_natCast (by norm_num),mul_comm w,Real.rpow_natCast_mul (by norm_num)]
    _ ≤ (4*(d:ℝ))^w*(10000*(b+1)+2) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; unfold tileRate; ring

theorem grid_upper (b : ℕ) (hr : 1 ≤ R) (hp : 3 ≤ p) (hs : R^(p/2) ≤ S) :
    let d := R^(p/2)
    let e := R^(p-p/2)
    gridCost b d d S e ≤ S*rankScale R p*gridRate b+1 := by
  let d := R^(p/2)
  let e := R^(p-p/2)
  have hd : 0 < d := pow_pos hr _
  let L := 48^Nat.clog 4 d*(10000*(b+1))
  have hc : gridCost b d d S e ≤ gridColumns S e d 0 L + 1 := by
    unfold gridCost gridColumns
    have h := MomentGrid.single hd (le_refl d)
    rw [Nat.mul_comm 2 (d^2)]
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ h).trans_eq (one_mul _))))
  have hu : (gridColumns S e d 0 L : ℝ) ≤ tiled S e d w * tileRate b :=
    grid_bound hd (tile_bound b hd)
  refine hc.trans (Nat.succ_le_succ ?_)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul]
  have ht : 0 ≤ tileRate b := by unfold tileRate; positivity
  refine hu.trans ((mul_le_mul_of_nonneg_right (tile hr hp hs) ht).trans ?_)
  rw [mul_comm (4:ℝ) _,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

end DyadicRank.StoredFast
