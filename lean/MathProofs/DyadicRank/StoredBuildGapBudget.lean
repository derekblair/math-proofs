import MathProofs.DyadicRank.StoredBuildDelivery
import MathProofs.DyadicRank.StoredCutBudget

/-! Compare the elementary contraction with the fast rank quota.
Either the actual volume fits an allowance or one can pay separately
for the difference of the two rank exponents. -/
noncomputable section
namespace DyadicRank.StoredBuild
open MomentGrid (rankScale)
open MomentLocal (quota)
open StoredCut (budget volume)
variable {n e ρ p A : ℕ}

def rankLoss (ρ p : ℕ) := ⌈(ρ : ℝ)^(((p/2 : ℕ) : ℝ)/5)⌉₊

theorem rankLoss_power (hr : 1 ≤ ρ) (p : ℕ) :
    ρ^p ≤ rankScale ρ p * rankLoss ρ p := by
  have hu : 0 < (ρ : ℝ) := by exact_mod_cast (show 0 < ρ from hr)
  have he : (p : ℝ) = exponent p MomentGrid.w + ((p/2 : ℕ) : ℝ)/5 := by
    rw [exponent,MomentGrid.w]
    ring
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow,← Real.rpow_natCast,he,Real.rpow_add hu]
  unfold rankScale rankLoss
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.rpow_nonneg hu.le _) (Nat.cast_nonneg _)

theorem rankLoss_one (p : ℕ) : rankLoss 1 p = 1 := by
  simp [rankLoss]

theorem budget_rank (n e : ℕ) (hr : 1 ≤ ρ) (p : ℕ) :
    budget n e ρ p ≤ quota n e ρ p * rankLoss ρ p := by
  have ht := rankLoss_power hr p
  have h : 1 ≤ rankLoss ρ p :=
    Nat.pos_of_mul_pos_left ((pow_pos (show 0 < ρ from hr) p).trans_le ht)
  rw [budget,quota,Nat.add_mul (e*ρ),Nat.mul_assoc (n+1)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ h)
    (Nat.mul_le_mul_left _ ((min_le_left _ _).trans ht))

theorem budget_one (n e p : ℕ) : budget n e 1 p ≤ quota n e 1 p := by
  simpa only [rankLoss_one,mul_one] using budget_rank n e (le_refl 1) p

theorem budget_threshold (h : (n+1)*volume n p ρ ≤ quota n e ρ p * A) :
    budget n e ρ p ≤ quota n e ρ p * (1+A) := by
  rw [budget,Nat.mul_add,mul_one]
  exact Nat.add_le_add (Nat.le_add_right _ _) h

theorem scaled_limit (d b : ℕ) (h : budget n e ρ p ≤ quota n e ρ p * A) :
    limit n e d p ρ b ≤ quota n e ρ p * (A * coefficient d p b) := by
  rw [limit_eq,← Nat.mul_assoc (quota n e ρ p)]
  exact Nat.mul_le_mul_right _ h

theorem rank_one_limit (n e d p b : ℕ) :
    limit n e d p 1 b ≤ quota n e 1 p * coefficient d p b := by
  rw [limit_eq]
  exact Nat.mul_le_mul_right _ (budget_one n e p)

end DyadicRank.StoredBuild
