import MathProofs.DyadicRank.MomentScaleControl

/-! Separate the quadratic work on paths from the exponent for
the blocked traversal. The algorithm never evaluates the ceiling. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier

theorem pathRate_scale (d r k : ℕ) (hr : 1 ≤ r) :
    pathRate d r (width d r k) ≤ r^2 * pathRate d 1 (width d 1 k) := by
  let x := width d 1 k
  let a := d + d*(6+2*d)*x
  let b := d*(8*d+4)*x^2
  have h : r ≤ r^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hr
  calc
    _ = 3 + a*r + b*r^2 := by
      rw [width_scale d r k]
      dsimp only [a,b,x,pathRate,productRate,levelRate,vectorRate]
      ring
    _ ≤ 3*r^2 + a*r^2 + b*r^2 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.le_mul_of_pos_right _ (hr.trans h))
        (Nat.mul_le_mul_left _ h)) _
    _ = _ := by
      dsimp only [a,b,x,pathRate,productRate,levelRate,vectorRate]
      ring

def rankScale (r p : ℕ) := ⌈(r : ℝ)^exponent p w⌉₊

theorem rankScale_theta (r : ℕ) :
    rankScale r 3 = ⌈(r : ℝ)^(14/5 : ℝ)⌉₊ := by
  rw [rankScale,theta_exponent,w]

theorem square_le_scale {r p : ℕ} (hr : 1 ≤ r) (hp : 3 ≤ p) :
    r^2 ≤ rankScale r p := by
  have hw : 2 ≤ w := by norm_num [w]
  have he : exponent 3 w ≤ exponent p w := Sieve.exponent_mono w hw hp
  rw [theta_exponent] at he
  have ht := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (r:ℝ) by exact_mod_cast hr) (hw.trans he)
  rw [Real.rpow_two] at ht
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow]
  exact ht.trans (Nat.le_ceil _)

theorem scale_pos {r p : ℕ} (hr : 1 ≤ r) (hp : 3 ≤ p) :
    1 ≤ rankScale r p :=
  (pow_pos (show 0 < r from hr) 2).trans_le (square_le_scale hr hp)

end DyadicRank.MomentGrid
