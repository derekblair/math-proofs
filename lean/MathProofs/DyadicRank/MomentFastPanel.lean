import MathProofs.DyadicRank.MomentScaleOpening

/-! The rank-48 schedules used in host preparation have dimensions
r and 2r. Charge them at the same multiplier as the blocked leaves. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open MomentGrid (rankScale square_le_scale)
variable {r p : ℕ}

theorem rank_le_scale (hr : 1 ≤ r) (hp : 3 ≤ p) : r ≤ rankScale r p :=
  (show r ≤ r^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hr).trans (square_le_scale hr hp)

theorem panels_scale (hr : 1 ≤ r) (hp : 3 ≤ p) :
    48^(Nat.clog 2 r / 2) ≤ 7*rankScale r p ∧
    48^(Nat.clog 2 (2*r) / 2) ≤ 49*rankScale r p := by
  have hx : (r:ℝ)^(14/5:ℝ) ≤ rankScale r p := by
    have he : exponent 3 MomentGrid.w ≤ exponent p MomentGrid.w :=
      Sieve.exponent_mono MomentGrid.w (by norm_num [MomentGrid.w]) hp
    rw [theta_exponent] at he
    exact (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (r:ℝ) by exact_mod_cast hr) he).trans (Nat.le_ceil _)
  have h₂ : (2*(r:ℝ))^(14/5:ℝ) ≤ 7*(rankScale r p : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul Rank48.exponent.2.le hx (by positivity) (by norm_num)
  constructor
  · exact_mod_cast (PanelDet.scale_exponent r hr).trans h₂
  · have h := PanelDet.scale_exponent (2*r) (by omega)
    push_cast at h
    have ht : (48:ℝ)^(Nat.clog 2 (2*r) / 2) ≤ 49*(rankScale r p : ℝ) := by
      refine h.trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact (mul_le_mul Rank48.exponent.2.le h₂ (by positivity) (by norm_num)).trans_eq (by ring)
    exact_mod_cast ht

def engineRow (r W : ℕ) :=
  let b := PanelVote.engineWidth (2*r) W
  3*setupUnit (2*r) b + (8*b+148000)*49*SevenWords.price b

theorem engine_scale (W : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    PanelVote.inverseFee (2*r) W ≤ rankScale r p * engineRow r W := by
  let b := PanelVote.engineWidth (2*r) W
  have hs : 2*r+1 ≤ 3*rankScale r p := by have := rank_le_scale hr hp; omega
  have hu := (setup_le_units (2*r) b).trans (Nat.mul_le_mul_right _ hs)
  have hi := Nat.mul_le_mul_right (SevenWords.price b)
    (Nat.mul_le_mul_left (8*b+148000) (panels_scale hr hp).2)
  refine (Nat.add_le_add hu hi).trans_eq ?_
  dsimp only [engineRow,b]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
