import MathProofs.DyadicRank.StoredHitColumn

/-! Charge the address list to the scan term already paid by sparse
elimination. The bound does not charge a dense scan for every row. -/
noncomputable section
namespace DyadicRank.StoredHit
open Finset
open StoredPivot (active hits scanFee)
variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J]

def unitCost (A b : ℕ) := A+1 + pushFee A + readFee A b

theorem cost_le (A b d h : ℕ) (hh : h ≤ d) :
    cost A b d h ≤ (2*d+d*h)*unitCost A b := by
  have hu : A+1 ≤ unitCost A b := by unfold unitCost; omega
  have hv : pushFee A ≤ unitCost A b := by unfold unitCost; omega
  have hw : readFee A b ≤ unitCost A b := Nat.le_add_left _ _
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left d hu)
    (Nat.mul_le_mul hh hv)) (Nat.mul_le_mul_left d (Nat.mul_le_mul_left h hw))).trans_eq ?_
  ring

def charge (A b : ℕ) (R : I → Finset J) (j : J) :=
  cost A b (Fintype.card I) (hits R j).card

theorem charge_le (K : Type) [Field K] [DecidableEq K] (A b : ℕ) (R : I → Finset J) :
    (∑ j ∈ active R, charge A b R j) ≤ scanFee K R * unitCost A b := by
  refine (sum_le_sum (s := active R) (fun j _ =>
    cost_le A b _ _ (card_le_univ (hits R j)))).trans ?_
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ (Fintype.card I^2)).trans (Nat.le_add_right _ _))

theorem rank_charge [Fintype J] (K : Type) [Field K] [DecidableEq K]
    (A b : ℕ) (R : I → Finset J) :
    let d := Fintype.card I
    (∑ j ∈ active R, charge A b R j) ≤
      (3*d*Sparse.mass R univ+4*d^3)*unitCost A b :=
  (charge_le K A b R).trans (Nat.mul_le_mul_right _ (StoredPivot.scan_bound K R))

end DyadicRank.StoredHit
