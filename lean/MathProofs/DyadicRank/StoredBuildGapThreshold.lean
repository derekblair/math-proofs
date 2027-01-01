import MathProofs.DyadicRank.StoredBuildGapBudget

/-! Two sufficient volume tests with no dependence on the number
of distinct two-step walks. The density test uses the raw input
length, as does the quota against which it is compared. -/
noncomputable section
namespace DyadicRank.StoredBuild
open MomentGrid (rankScale)
open MomentLocal (quota)
open StoredCut (budget volume)
variable {n e ρ p A v : ℕ}

theorem budget_dense (ρ p : ℕ) (hd : (n+1)^2 ≤ e*A) :
    budget n e ρ p ≤ quota n e ρ p * (1+A) := by
  apply budget_threshold
  calc
    _ ≤ (n+1)*((n+1)*ρ) := Nat.mul_le_mul_left _ (min_le_right _ _)
    _ = (n+1)^2*ρ := by ring
    _ ≤ e*A*ρ := Nat.mul_le_mul_right _ hd
    _ = e*ρ*A := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem budget_direct (e : ℕ) (hv : (n+1)*ρ ≤ rankScale ρ p) :
    budget n e ρ p ≤ quota n e ρ p :=
  Nat.add_le_add_left (Nat.mul_le_mul_left (n+1) ((min_le_right _ _).trans hv)) (e*ρ)

theorem budget_large_rank (e : ℕ) (hr : 1 ≤ ρ) (hn : n+1 ≤ ρ^v)
    (hv : 5*(v+1) + p/2 ≤ 5*p) : budget n e ρ p ≤ quota n e ρ p := by
  have hx : 5*((v+1 : ℕ) : ℝ) + ((p/2 : ℕ) : ℝ) ≤ 5*p := by exact_mod_cast hv
  have he : ((v+1 : ℕ) : ℝ) ≤ exponent p MomentGrid.w := by
    rw [exponent,MomentGrid.w]
    linarith
  apply budget_direct
  refine (Nat.mul_le_mul_right ρ hn).trans ?_
  rw [← pow_succ]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) he).trans (Nat.le_ceil _)

end DyadicRank.StoredBuild
