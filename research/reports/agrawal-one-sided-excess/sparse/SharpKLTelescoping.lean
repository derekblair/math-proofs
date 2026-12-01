import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpKL
open Real
open scoped BigOperators

theorem inv_sqrt_telescoping_term {k : Nat} (hk : 0<k) :
    (1:ℝ)/sqrt (k:ℝ) ≤ 2*(sqrt (k:ℝ)-sqrt ((k-1:Nat):ℝ)) := by
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  let x := sqrt (k:ℝ)
  let y := sqrt ((k-1:Nat):ℝ)
  have hx : 0<x := Real.sqrt_pos.2 hkR
  have hxy : y≤x := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
  have hx2 : x^2 = k := Real.sq_sqrt hkR.le
  have hy2 : y^2 = ((k-1:Nat):ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one] at hy2
  have hprod : (x-y)*(x+y)=1 := by nlinarith only [hx2,hy2]
  have h := mul_le_mul_of_nonneg_left (show x+y≤2*x by linarith) (sub_nonneg.mpr hxy)
  rw [hprod] at h
  change (1:ℝ)/x≤2*(x-y)
  exact (div_le_iff₀ hx).2 (by linarith only [h])

theorem sum_inv_sqrt_le (m : Nat) :
    (∑ i ∈ Finset.range m, (1:ℝ)/sqrt (((i+1):Nat):ℝ)) ≤ 2*sqrt (m:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have h := inv_sqrt_telescoping_term (k:=m+1) (by omega)
      simp only [Nat.add_sub_cancel_right] at h
      linarith only [ih,h]

#print axioms sum_inv_sqrt_le
end SharpKL
