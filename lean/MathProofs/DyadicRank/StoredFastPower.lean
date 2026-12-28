import MathProofs.DyadicRank.MomentScaleLeaf

/-! The direct branch is cheap enough below the half-power
threshold as soon as there are at least three original roles.
Rounding the rank factor happens only after the power estimate. -/
noncomputable section
namespace DyadicRank.StoredFast
open MomentGrid (w rankScale)
variable {p R r : ℕ}

theorem power (hr : 1 ≤ R) {k : ℕ} (hk : (k : ℝ) ≤ exponent p w) :
    R^k ≤ rankScale R p := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hk).trans (Nat.le_ceil _)

theorem sides (hr : 1 ≤ R) (hp : 3 ≤ p) :
    R^(p/2)*R ≤ rankScale R p ∧ R^(p-p/2) ≤ rankScale R p := by
  have h₁ : 6*(p/2)+5 ≤ 5*p := by omega
  have h₂ : p-p/2+p/2 = p := by omega
  have h₃ : (6:ℝ)*((p/2 : ℕ) : ℝ)+5 ≤ 5*p := by exact_mod_cast h₁
  have h₄ : ((p-p/2 : ℕ) : ℝ)+((p/2 : ℕ) : ℝ) = p := by exact_mod_cast h₂
  rw [← pow_succ]
  constructor
  · apply power hr
    rw [Nat.cast_succ]
    unfold exponent w
    linarith
  · apply power hr
    unfold exponent w
    linarith [Nat.cast_nonneg (α := ℝ) (p/2)]

theorem scale (d p r : ℕ) :
    rankScale ((d+2)*r) p ≤ (d+2)^p * rankScale r p := by
  have he : exponent p w ≤ p := by
    unfold exponent
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (by norm_num [w]))
  have hu : (1 : ℝ) ≤ ((d+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d+2 by omega)
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Nat.cast_pow,
    ← Real.rpow_natCast]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu he) (Nat.le_ceil _)
    (by positivity) (by positivity)

theorem tile {S : ℕ} (hr : 1 ≤ R) (hp : 3 ≤ p) (hs : R^(p/2) ≤ S) :
    tiled S (R^(p-p/2) : ℕ) (R^(p/2) : ℕ) w ≤ 4*((S : ℝ)*rankScale R p) := by
  have h₁ : R ≤ S := ((pow_one _).symm.le.trans
    (Nat.pow_le_pow_right hr (show 1 ≤ p/2 by omega))).trans hs
  have h₂ : 0 < S := hr.trans h₁
  have h₃ : (1:ℝ) ≤ R := by exact_mod_cast hr
  have he := (tileCharge_le S R p w (by exact_mod_cast h₂) h₃).trans
    (mul_le_mul_of_nonneg_left (charge_le S R p w (by positivity) h₃ (by omega)
      (by norm_num [w])) (by norm_num))
  simp only [tileCharge,← Nat.cast_pow,Nat.cast_lt,ite_eq_right (not_lt.mpr h₁),
    ite_eq_right (not_lt.mpr hs)] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)) (by norm_num))

end DyadicRank.StoredFast
