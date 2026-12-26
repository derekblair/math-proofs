import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Star.Real

/-! A reconstruction radius for integer Gram determinants from row energies. -/
namespace DyadicRank.Gram
open Matrix Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- A diagonal bound controls the geometric mean of the nonnegative eigenvalues. -/
theorem det_le_diag_cap (A : Matrix I I ℝ) (hA : A.PosSemidef) (L : ℝ)
    (hd : ∀ i, A i i ≤ L) : A.det ≤ L ^ Fintype.card I := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    let d := Fintype.card I
    have hpos : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos
    let e := hA.isHermitian.eigenvalues
    have he (i : I) : 0 ≤ e i := hA.eigenvalues_nonneg i
    have hav := Real.geom_mean_le_arith_mean_weighted univ (fun _ : I => (d : ℝ)⁻¹) e
      (fun _ _ => by positivity) (by simp [d, Fintype.card_ne_zero]) (fun i _ => he i)
    have ht : ∑ i, e i ≤ (d : ℝ) * L := by
      calc
        _ = A.trace := by simpa [e] using hA.isHermitian.trace_eq_sum_eigenvalues.symm
        _ ≤ ∑ _ : I, L := sum_le_sum fun i _ => hd i
        _ = _ := by simp [d]
    rw [← mul_sum] at hav
    have havL := hav.trans ((mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp : (d : ℝ)⁻¹ * (d * L) = L))
    have hp := pow_le_pow_left₀ (prod_nonneg fun i _ => Real.rpow_nonneg (he i) _) havL d
    rw [← prod_pow] at hp
    have hi (i : I) : (e i ^ (d : ℝ)⁻¹) ^ d = e i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (he i), inv_mul_cancel₀ hpos.ne', Real.rpow_one]
    simpa only [hA.isHermitian.det_eq_prod_eigenvalues, RCLike.ofReal_real_eq_id, id_eq, hi]
      using hp

/-- The empty Gram determinant and singular Gram matrices use the same radius. -/
theorem det_int_gram_le (U : Matrix I J ℤ) (L : ℕ)
    (hd : ∀ i, ∑ j, U i j * U i j ≤ (L : ℤ)) :
    |(U * Uᵀ).det| ≤ (L : ℤ) ^ Fintype.card I := by
  let V := U.map (Int.castRingHom ℝ)
  have hg : (Int.castRingHom ℝ).mapMatrix (U * Uᵀ) = V * Vᴴ := by
    ext i j
    simp [V, Matrix.mul_apply]
  have h := posSemidef_self_mul_conjTranspose V
  have hb := det_le_diag_cap _ h L (fun i => by
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      (show (∑ j, (U i j : ℝ) * (U i j : ℝ)) ≤ L by exact_mod_cast hd i))
  rw [← abs_of_nonneg h.det_nonneg, ← hg, ← RingHom.map_det] at hb
  simp only [Int.coe_castRingHom] at hb
  exact_mod_cast hb

end DyadicRank.Gram
