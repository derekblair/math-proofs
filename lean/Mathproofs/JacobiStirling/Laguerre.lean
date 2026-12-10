import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A necessary condition for real splitting

The Laguerre expression `p'(x)^2 - p(x) p''(x)` is nonnegative when `p`
splits over the reals. We prove this directly from Mathlib's definition of
splitting as the multiplicative closure of constants and monic linear factors.
No assertion about the location or multiplicity of roots is needed.
-/

namespace JacobiStirling

open Polynomial

/-- The Laguerre expression is nonnegative for every split polynomial over a
linearly ordered commutative ring. -/
theorem laguerre_nonneg_of_splits {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : R[X]} (hp : p.Splits) (x : R) :
    0 ≤ p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
      obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := hp <;> simp
  | one => simp
  | mul p q _ _ hp hq =>
      have h := add_nonneg (mul_nonneg (sq_nonneg (q.eval x)) hp)
        (mul_nonneg (sq_nonneg (p.eval x)) hq)
      convert h using 1
      simp only [derivative_mul, derivative_add, eval_add, eval_mul]
      ring

/-- A negative rational Laguerre evaluation rules out splitting over `ℝ`. -/
theorem not_splits_of_rat_laguerre_neg (p : ℚ[X]) (x : ℚ)
    (h : p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x < 0) :
    ¬ (p.map (algebraMap ℚ ℝ)).Splits := by
  intro hp
  have hn := laguerre_nonneg_of_splits hp ((algebraMap ℚ ℝ) x)
  simp only [derivative_map, eval_map_apply] at hn
  simp only [eq_ratCast] at hn
  have hn' : 0 ≤ p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    simpa only [Rat.cast_sub, Rat.cast_pow, Rat.cast_mul] using hn
  exact (not_lt_of_ge hn') h

/-- Integer-polynomial version with an integer evaluation certificate. -/
theorem not_splits_of_int_laguerre_neg (p : ℤ[X]) (x : ℤ)
    (h : p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x < 0) :
    ¬ (p.map (algebraMap ℤ ℝ)).Splits := by
  intro hp
  have hn := laguerre_nonneg_of_splits hp ((algebraMap ℤ ℝ) x)
  simp only [derivative_map, eval_map_apply] at hn
  simp only [eq_intCast] at hn
  have hn' : 0 ≤ p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x := by
    apply (Int.cast_nonneg_iff (R := ℝ)).mp
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul] using hn
  exact (not_lt_of_ge hn') h

/-- Integer-polynomial version with an arbitrary rational evaluation certificate. -/
theorem not_splits_of_rat_laguerre_neg_int (p : ℤ[X]) (x : ℚ)
    (h : (p.map (algebraMap ℤ ℚ)).derivative.eval x ^ 2 -
      (p.map (algebraMap ℤ ℚ)).eval x *
        (p.map (algebraMap ℤ ℚ)).derivative.derivative.eval x < 0) :
    ¬ (p.map (algebraMap ℤ ℝ)).Splits := by
  have hn := not_splits_of_rat_laguerre_neg (p.map (algebraMap ℤ ℚ)) x h
  simpa only [map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ] using hn

#print axioms laguerre_nonneg_of_splits
#print axioms not_splits_of_rat_laguerre_neg
#print axioms not_splits_of_int_laguerre_neg
#print axioms not_splits_of_rat_laguerre_neg_int

end JacobiStirling
