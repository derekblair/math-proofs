import MathProofs.DyadicRank.MomentScalePath

/-! A common integer multiplier for every arity up to p. Rounding
the traversal to columns preserves this multiplier exactly. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier
variable {r j p : ℕ}

theorem traversalRate_scale (d k : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) (hj : j ≤ p) :
    traversalRate d j (width d r k) w ≤
      (rankScale r p : ℝ) * traversalRate d j (width d 1 k) w := by
  let x := width d 1 k
  let c := (j:ℝ) + 3 + (d:ℝ)*3
  let a := (d:ℝ) * (2 * overhead j) * (x:ℝ)^exponent j w
  have ha : 0 ≤ a := by unfold a overhead; positivity
  have ht : (1:ℝ) ≤ rankScale r p := by exact_mod_cast scale_pos hr hp
  have he : (r:ℝ)^exponent j w ≤ rankScale r p :=
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
      (Sieve.exponent_mono w (by norm_num [w]) hj)).trans (Nat.le_ceil _)
  calc
    _ = c + a * (r:ℝ)^exponent j w := by
      dsimp only [traversalRate,a,c,x]
      rw [width_scale d r k]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ (rankScale r p : ℝ) * c + a * rankScale r p := add_le_add
      (le_mul_of_one_le_left (by unfold c; positivity) ht) (mul_le_mul_of_nonneg_left he ha)
    _ = _ := by dsimp only [traversalRate,a,c,x]; ring

theorem walk_scale (n d B k : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) (hj : j ≤ p) :
    ⌈(n:ℝ)*traversalRate d j (width d r k) w * rate B⌉₊ ≤
      rankScale r p * ⌈(n:ℝ)*traversalRate d j (width d 1 k) w * rate B⌉₊ := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (traversalRate_scale d k hr hp hj) (Nat.cast_nonneg n)) (rate_nonneg B)
  refine ht.trans ?_
  rw [mul_left_comm (n:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem leafBound_scale (n d B α k m : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) (hj : j ≤ p) :
    leafBound n d B α r k m j ≤ rankScale r p * leafBound n d B α 1 k m j := by
  have h := square_le_scale hr hp
  have hx := (pathRate_scale d r k hr).trans (Nat.mul_le_mul_right _ h)
  have hy := (selectFee_scale n d r k j hr).trans (Nat.mul_le_mul_right _ h)
  have hz := Nat.add_le_add (Nat.mul_le_mul_right (opColumns B)
    (Nat.mul_le_mul_left (m*n) hx)) (walk_scale n d B k hr hp hj)
  refine (Nat.add_le_add (Nat.mul_le_mul_right (factor B α) hz)
    (Nat.mul_le_mul_left (2*(2^d-1)) hy)).trans_eq ?_
  dsimp only [leafBound]
  ring

end DyadicRank.MomentGrid
