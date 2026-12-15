import MathProofs.DyadicRank.Reconstruction
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Perm

/-! Determinant and adjugate certificates. This uses the Leibniz bound
instead of Hadamard. For dimension d and entries bounded by W, both
give O(d log(n+2)) bits when d,W ≤ n. -/
namespace DyadicRank.Gram
open Matrix Finset
variable {I J K : Type} [Fintype I] [DecidableEq I]

def cap (d W : ℕ) := d.factorial * W ^ d

theorem cap_bits (d W : ℕ) :
    Nat.clog 2 (cap d W) ≤ (Nat.clog 2 d + Nat.clog 2 W) * d := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul, pow_add, mul_pow]
  exact Nat.mul_le_mul (d.factorial_le_pow.trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

theorem det_bound (H : Matrix I I ℤ) (W : ℕ) (hw : ∀ i j, |H i j| ≤ W) :
    |H.det| ≤ cap (Fintype.card I) W := by
  rw [det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, (W : ℤ) ^ Fintype.card I := by
      apply sum_le_sum
      intro σ _
      rw [Units.smul_def, smul_eq_mul, abs_mul, Equiv.Perm.sign_abs, one_mul,
        abs_prod, ← card_univ (α := I), ← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hw _ _)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm]
      simp [cap]

theorem adj_bound (H : Matrix I I ℤ) (W : ℕ) (hW : 1 ≤ W)
    (hw : ∀ i j, |H i j| ≤ W) (i j : I) :
    |H.adjugate i j| ≤ cap (Fintype.card I) W := by
  rw [adjugate_apply]
  apply det_bound
  intro x y
  by_cases hx : x = j
  · subst x
    rw [updateRow_self, Pi.single_apply]
    split <;> simp
    omega
  · rw [updateRow_ne hx]
    exact hw _ _

def reduce (p : ℕ) (H : Matrix I I ℤ) := (Int.castRingHom (ZMod p)).mapMatrix H

/-- A nonzero determinant remains nonzero on every selected good prime. -/
theorem good_det (H : Matrix I I ℤ) (p : ℕ) (hp : p.Prime) (hg : p.Coprime H.det.natAbs) :
    (reduce p H).det ≠ 0 := by
  intro he
  have hz : (H.det : ZMod p) = 0 := (Int.cast_det H).trans he
  exact hp.coprime_iff_not_dvd.mp hg (Int.natCast_dvd_natCast.mp
    (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)))

/-- Even singular reductions are valid when using polynomial cofactors. -/
theorem crt_exact (H : Matrix I I ℤ) (W : ℕ) (hW : 1 ≤ W)
    (hw : ∀ i j, |H i j| ≤ W) :
    let B := cap (Fintype.card I) W
    reconstruct 1 Nat.one_pos B (fun p => (reduce p H).det) = H.det ∧
    ∀ i j, reconstruct 1 Nat.one_pos B
      (fun p => (reduce p H).adjugate i j) = H.adjugate i j := by
  constructor
  · exact reconstruct_exact _ _ _ _ _ (det_bound H W hw) (fun p _ _ => (Int.cast_det H).symm)
  · intro i j
    apply reconstruct_exact _ _ _ _ _ (adj_bound H W hW hw i j)
    intro p _ _
    exact congrArg (fun A : Matrix I I (ZMod p) => A i j)
      ((Int.castRingHom (ZMod p)).map_adjugate H).symm

variable [Fintype J]

omit [Fintype I] [DecidableEq I] in
theorem gram_bound (U : Matrix I J ℤ) (hu : ∀ i j, |U i j| ≤ 1) (i j : I) :
    |(U * Uᵀ) i j| ≤ (Fintype.card J : ℤ) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : J, (1 : ℤ) := by
      apply sum_le_sum
      intro k _
      rw [transpose_apply, abs_mul]
      exact (mul_le_mul (hu i k) (hu j k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

omit [DecidableEq I] in
theorem gram_rank (U : Matrix I J ℚ) : (U * Uᵀ).rank = U.rank :=
  rank_self_mul_transpose U

/-- The witness C is only needed for the proof. The left side uses the
original rows, their cross Gram matrix and the adjugate. -/
theorem scaled (U : Matrix I J ℚ) (A : Matrix K J ℚ)
    (span : ∃ C : Matrix K I ℚ, A = C * U) :
    (A * Uᵀ) * (U * Uᵀ).adjugate * U = (U * Uᵀ).det • A := by
  obtain ⟨C, rfl⟩ := span
  rw [Matrix.mul_assoc C U, Matrix.mul_assoc C, mul_adjugate,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

end DyadicRank.Gram
