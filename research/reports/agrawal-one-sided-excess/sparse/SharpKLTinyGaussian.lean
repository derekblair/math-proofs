import SharpKLTelescoping
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

/-- A decreasing Gaussian on square-root intervals majorizes the discrete
inverse-square-root exponential sum, without a singular integrand. -/
theorem gaussian_discrete_sum_le {b : ℝ} (hb : 0<b) (m : ℕ) :
    (∑ j ∈ Finset.range m, (1:ℝ)/sqrt (((j+1):ℕ):ℝ) * exp (-b*(((j+1):ℕ):ℝ))) ≤
      sqrt (π / b) := by
  let g := fun x : ℝ => exp (-b*x^2)
  have hInt : Integrable g := integrable_exp_neg_mul_sq hb
  have hCont : Continuous g := by unfold g; fun_prop
  have hLoc (j : ℕ) :
      (1:ℝ)/sqrt (((j+1):ℕ):ℝ)*exp (-b*(((j+1):ℕ):ℝ)) ≤
        2 * (∫ x in sqrt (j:ℝ)..sqrt (((j+1):ℕ):ℝ), g x) := by
    let y := sqrt (j:ℝ)
    let z := sqrt (((j+1):ℕ):ℝ)
    let c := exp (-b*(((j+1):ℕ):ℝ))
    have hy : 0≤y := sqrt_nonneg _
    have hyz : y≤z := sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
    have hz : z^2=((j+1:ℕ):ℝ) := sq_sqrt (Nat.cast_nonneg _)
    have hcomp : (∫ _x in y..z, c) ≤ ∫ x in y..z, g x := by
      apply intervalIntegral.integral_mono_on hyz (continuous_const.intervalIntegrable y z)
        (hCont.intervalIntegrable y z)
      intro x hx
      have hxx : 0≤x := hy.trans hx.1
      have hx2 : x^2≤z^2 := by
        simpa only [pow_two] using mul_self_le_mul_self hxx hx.2
      unfold c g
      apply Real.exp_le_exp.mpr
      rw [←hz]
      exact mul_le_mul_of_nonpos_left hx2 (neg_nonpos.mpr hb.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hcomp
    have hstep := mul_le_mul_of_nonneg_right
      (inv_sqrt_telescoping_term (k:=j+1) (by omega)) (show 0≤c by dsimp [c]; positivity)
    rw [Nat.add_sub_cancel_right] at hstep
    change (1:ℝ)/z*c ≤ 2*(∫ x in y..z, g x)
    change (1:ℝ)/z*c ≤ 2*(z-y)*c at hstep
    linarith only [hstep,hcomp]
  have hPrefix (m : ℕ) :
      (∑ j ∈ Finset.range m, (1:ℝ)/sqrt (((j+1):ℕ):ℝ) * exp (-b*(((j+1):ℕ):ℝ))) ≤
        2*(∫ x in (0:ℝ)..sqrt (m:ℝ), g x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ←intervalIntegral.integral_add_adjacent_intervals
        (hCont.intervalIntegrable 0 (sqrt (m:ℝ))) (hCont.intervalIntegrable (sqrt (m:ℝ)) (sqrt (((m+1):ℕ):ℝ)))]
      linarith only [ih,hLoc m]
  have hI : (∫ x in (0:ℝ)..sqrt (m:ℝ), g x) ≤ ∫ x in Ioi (0:ℝ), g x := by
    rw [intervalIntegral.integral_of_le (sqrt_nonneg _)]
    exact setIntegral_mono_set hInt.integrableOn
      (Filter.Eventually.of_forall fun x => (exp_pos (-b*x^2)).le)
      (Filter.Eventually.of_forall fun _ hx => hx.1)
  have hgauss : (∫ x in Ioi (0:ℝ), g x) = sqrt (π/b)/2 := integral_gaussian_Ioi b
  linarith only [hPrefix m,hI,hgauss]

#print axioms gaussian_discrete_sum_le
end SharpKL
