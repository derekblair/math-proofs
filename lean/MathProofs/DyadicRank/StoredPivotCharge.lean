import MathProofs.DyadicRank.StoredPivotFactor

/-! Count field operations, zero tests, support probes and initial
cells on shared tables. The order and incidence lists themselves
are separate. A division counts as one field operation here. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Finset
open Sparse (mass)
variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

omit [LinearOrder I] in
theorem hit_mass (R : I → Finset J) :
    (∑ j ∈ active R, (hits R j).card) ≤ mass R univ := by
  have he (j : J) : (hits R j).card = ∑ i, if j ∈ R i then (1 : ℕ) else 0 := by
    rw [hits,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
  have hm : (∑ j ∈ active R, (hits R j).card) ≤ ∑ j, (hits R j).card :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  refine hm.trans ?_
  simp_rw [he]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
  exact (congrArg Finset.card (show univ.filter (fun j => j ∈ R i) = R i by ext; simp)).le

/-- Per column one membership and one zero test per row, plus
one addition per hit and output row. Per success one normalization
and a multiply and subtraction per entry of the row transform. -/
def scanFee (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) :=
  let d := Fintype.card I
  d^2 + (∑ j ∈ active R, (2*d+d*(hits R j).card)) + (run K R).length*(d+2*d^2)

theorem scan_bound (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) :
    let d := Fintype.card I
    scanFee K R ≤ 3*d*mass R univ + 4*d^3 := by
  intro d
  have h := (run_spec K R).1.trans (mat K R).rank_le_card_height
  have ha : (active R).card ≤ mass R univ := card_biUnion_le
  change (run K R).length ≤ d at h
  have hs : d^2 ≤ d^3 := by
    cases d with
    | zero => simp
    | succ k => exact Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  dsimp only [scanFee]
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum]
  refine (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_left _ (hit_mass R))))
    (Nat.mul_le_mul_right _ h)).trans ?_
  change d^2 + (mass R univ * (2*d) + d * mass R univ) + d*(d+2*d^2) ≤ _
  nlinarith

end DyadicRank.StoredPivot
