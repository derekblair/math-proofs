import Mathlib.Data.List.GetD
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact evaluation of a polynomial and its first two derivatives

The recursive evaluator uses rational arithmetic on ascending integer coefficient
lists. Its specification is proved from polynomial differentiation; numeric
certificates subsequently use `norm_num` on this evaluator.
-/

namespace JacobiStirling
open Polynomial

def jet (cs : List ℤ) (x : ℚ) : ℚ × ℚ × ℚ :=
  match cs with
  | [] => (0, 0, 0)
  | c :: cs =>
    let j := jet cs x
    ((c : ℚ) + x * j.1, j.1 + x * j.2.1, 2 * j.2.1 + x * j.2.2)

theorem jet_spec (cs : List ℤ) (x : ℚ) :
    jet cs x =
      (((ofCoeffList cs).map (algebraMap ℤ ℚ)).eval x,
       ((ofCoeffList cs).map (algebraMap ℤ ℚ)).derivative.eval x,
       ((ofCoeffList cs).map (algebraMap ℤ ℚ)).derivative.derivative.eval x) := by
  induction cs with
  | nil => simp [jet]
  | cons c cs ih =>
    simp only [jet, ih, ofCoeffList_cons, Polynomial.map_add, Polynomial.map_mul,
      map_C, map_X, derivative_add, derivative_mul, derivative_C, derivative_X,
      derivative_zero, derivative_one, eval_add, eval_mul, eval_C, eval_X,
      eval_zero, eval_one]
    simp only [algebraMap_int_eq, Int.coe_castRingHom]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> ring

def laguerreValue (cs : List ℤ) (x : ℚ) : ℚ :=
  let j := jet cs x
  j.2.1 ^ 2 - j.1 * j.2.2

theorem laguerreValue_spec (cs : List ℤ) (x : ℚ) :
    laguerreValue cs x =
      ((ofCoeffList cs).map (algebraMap ℤ ℚ)).derivative.eval x ^ 2 -
      ((ofCoeffList cs).map (algebraMap ℤ ℚ)).eval x *
      ((ofCoeffList cs).map (algebraMap ℤ ℚ)).derivative.derivative.eval x := by
  simp only [laguerreValue, jet_spec]

theorem natDegree_ofCoeffList (cs : List ℤ) (d : ℕ)
    (hlen : cs.length = d + 1) (hlead : cs.getD d 0 ≠ 0) :
    (ofCoeffList cs).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_ofCoeffList]
    exact List.getD_eq_default _ _ (by omega)
  · simpa only [coeff_ofCoeffList] using hlead

#print axioms jet_spec
#print axioms laguerreValue_spec
#print axioms natDegree_ofCoeffList

end JacobiStirling
