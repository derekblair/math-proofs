import MathProofs.PosetSharedMiddle.Binomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The margin arithmetic

PR #318 substitutes `q₃ = 1/F(D)` and `η = q₃/12` into ACPP v2 for `D ≥ 4`. The three
inequalities that the substitution needs:

* `margin_case_C`: `c₀ + η < 67/242`, so Case C of Lemma 2.3 is still excluded. This uses
  `F(D) ≥ F(4) = 225` and `√5 > 2.236`.
* `margin_correction`: `(5 + 3√5) η < q₃`, the correction bound in §3.2(iii) (`√5 < 7/3`).
* `margin_first_vertex`: `η < M/6` whenever `M ≥ 1/(D+1)`, which finishes §4.3
  (`F(D) ≥ D + 1`).

`acpp_margin_lt` records that the new margin exceeds the printed one,
`(D+1)^{-3(D+1)}/12` (ACPP v2, Theorem 1.3).
-/

namespace PosetSharedMiddle

theorem sqrt_five_gt : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem sqrt_five_lt : Real.sqrt 5 < 7 / 3 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem margin_case_C {D : ℕ} (hD : 4 ≤ D) : c0 + 1 / (12 * (F D : ℝ)) < 67 / 242 := by
  have hF : (225 : ℝ) ≤ F D := by exact_mod_cast F_ge_225 hD
  have hη : 1 / (12 * (F D : ℝ)) ≤ 1 / 2700 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hs := sqrt_five_gt
  unfold c0
  linarith

theorem margin_correction (D : ℕ) :
    (5 + 3 * Real.sqrt 5) * (1 / (12 * (F D : ℝ))) < 1 / (F D : ℝ) := by
  have hF : (0 : ℝ) < F D := by exact_mod_cast F_pos D
  have h12 : 5 + 3 * Real.sqrt 5 < 12 := by linarith [sqrt_five_lt]
  calc (5 + 3 * Real.sqrt 5) * (1 / (12 * (F D : ℝ))) < 12 * (1 / (12 * (F D : ℝ))) :=
        mul_lt_mul_of_pos_right h12 (by positivity)
    _ = 1 / (F D : ℝ) := by
        field_simp

theorem margin_first_vertex {D : ℕ} (hD : 1 ≤ D) {M : ℝ} (hM : 1 / ((D : ℝ) + 1) ≤ M) :
    1 / (12 * (F D : ℝ)) < M / 6 := by
  have hF : (D : ℝ) + 1 ≤ F D := by exact_mod_cast succ_le_F hD
  have hpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  calc 1 / (12 * (F D : ℝ)) ≤ 1 / (12 * ((D : ℝ) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ < 1 / (6 * ((D : ℝ) + 1)) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    _ = (1 / ((D : ℝ) + 1)) / 6 := by rw [div_div, mul_comm]
    _ ≤ M / 6 := by linarith

theorem marginArithmetic : MarginArithmetic :=
  fun _ hD => ⟨margin_case_C hD, margin_correction _,
    fun _ hM => margin_first_vertex (by omega) hM⟩

/-- The new margin `1/(12 F(D))` exceeds the margin `(D+1)^{-3(D+1)}/12` printed in
ACPP v2, Theorem 1.3, for every `D ≥ 1`. -/
theorem acpp_margin_lt {D : ℕ} (hD : 1 ≤ D) :
    1 / (12 * (((D + 1) ^ (3 * (D + 1)) : ℕ) : ℝ)) < 1 / (12 * (F D : ℝ)) := by
  have hF : (0 : ℝ) < F D := by exact_mod_cast F_pos D
  have hlt : (F D : ℝ) < (((D + 1) ^ (3 * (D + 1)) : ℕ) : ℝ) := by exact_mod_cast F_lt_acpp hD
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

end PosetSharedMiddle
