import MathProofs.DyadicRank.MomentShoreReports

/-! A proper split decreases the number of active roles on both
children. Only the two unsplit terms pay for a full-size child. -/
namespace DyadicRank.MomentShore
open Finset

def step (k r : ℕ) := 11 + 2^k * (4*fan k r + 2)

def allowance (k r d a : ℕ) := 2^d * (step k r * (d+1))^a

theorem allowance_pos (k r d a : ℕ) : 1 ≤ allowance k r d a := by
  change 0 < allowance k r d a
  unfold allowance step
  positivity

theorem allowance_mono (k r d : ℕ) {a b : ℕ} (h : a ≤ b) :
    allowance k r d a ≤ allowance k r d b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold step; positivity) h)

theorem allowance_leaf (k r : ℕ) {a : ℕ} (ha : 0 < a) : 6 ≤ allowance k r 0 a := by
  refine le_trans ?_ (allowance_mono k r 0 ha)
  simp only [allowance,pow_zero,pow_one,Nat.mul_one,Nat.one_mul,step]
  omega

theorem allowance_step (k r d a : ℕ) :
    2 * allowance k r d (a+1) + step k r * allowance k r d a ≤
      allowance k r (d+1) (a+1) := by
  let X := step k r * (d+1)
  have hp : X^a ≤ (X + step k r)^a := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  calc
    _ ≤ (2*2^d*(X+step k r))*X^a := by
      change 2*(2^d*X^(a+1)) + step k r * (2^d*X^a) ≤ _
      rw [pow_succ]
      exact (Nat.le_add_right _ (step k r * (2^d*X^a))).trans_eq (by ring)
    _ ≤ (2*2^d*(X+step k r))*(X+step k r)^a := Nat.mul_le_mul_left _ hp
    _ = _ := by
      rw [allowance,pow_succ 2 d,Nat.mul_succ (step k r) (d+1),pow_succ _ a]
      dsimp only [X]
      ring

theorem proper_cost {F Y : ℕ} (hy : 1 ≤ Y) :
    1 + F * (Y+Y+1+1) + 1 ≤ (4*F+2)*Y := by
  have h := Nat.mul_le_mul_left F (show Y+Y+1+1 ≤ 4*Y by omega)
  exact (show 1 + F * (Y+Y+1+1) + 1 ≤ F*(4*Y) + 2*Y by omega).trans_eq (by ring)

variable {I : Type} [DecidableEq I] [Fintype I]

theorem sum_jobs (A : Finset I) (r d a : ℕ) (cost : Finset I → ℕ)
    (h : ∀ B ∈ A.powerset, cost B ≤
      (if B = ∅ then allowance (Fintype.card I) r d (a+1) +
        5*allowance (Fintype.card I) r d a else 0) +
      (if B = A then allowance (Fintype.card I) r d (a+1) +
        5*allowance (Fintype.card I) r d a else 0) +
      (4*fan (Fintype.card I) r+2)*allowance (Fintype.card I) r d a) :
    1 + ∑ B ∈ A.powerset, cost B ≤ allowance (Fintype.card I) r (d+1) (a+1) := by
  let k := Fintype.card I
  let X := allowance k r d (a+1)
  let Y := allowance k r d a
  let T := 4*fan k r+2
  have hu : A.powerset.card ≤ 2^k := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (card_le_univ A)
  have hs : ∑ B ∈ A.powerset, cost B ≤ X+5*Y + (X+5*Y) + A.powerset.card*(T*Y) := by
    refine (sum_le_sum h).trans_eq ?_
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq' A.powerset ∅,sum_ite_eq' A.powerset A,
      ite_eq_left (mem_powerset.mpr (empty_subset A)),ite_eq_left (mem_powerset.mpr (Subset.refl A)),
      sum_const,Nat.nsmul_eq_mul]
  have hy : 1 ≤ Y := allowance_pos _ _ _ _
  refine le_trans (Nat.add_le_add_left hs 1) (le_trans ?_ (allowance_step k r d a))
  calc
    _ ≤ 2*X + (11*Y + 2^k*(T*Y)) := by
      have ht := Nat.mul_le_mul_right (T*Y) hu
      omega
    _ = 2*X + step k r * Y := by unfold step; dsimp only [T]; ring

end DyadicRank.MomentShore
