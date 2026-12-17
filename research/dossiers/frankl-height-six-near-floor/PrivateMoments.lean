import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset
namespace FranklHeightSixPrivate

/-- Second-moment bound in integral sample counts, restricted to support. -/
theorem support_cauchy {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℕ) :
    (∑ x ∈ S, z x)^2 ≤ (S.filter (fun x => z x ≠ 0)).card * ∑ x ∈ S, (z x)^2 := by
  let T := S.filter (fun x => z x ≠ 0)
  have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => 1 : ι → ℕ) z
  have hS : ∑ x ∈ T, z x = ∑ x ∈ S, z x := by
    rw [show T = S.filter (fun x => z x ≠ 0) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : z i = 0 <;> simp [h]
  have hQ : ∑ x ∈ T, (z x)^2 = ∑ x ∈ S, (z x)^2 := by
    rw [show T = S.filter (fun x => z x ≠ 0) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : z i = 0 <;> simp [h]
  simpa [hS,hQ] using h

/-- Numeric deduction from seven draws with pair non-positive 
correlation and six available private-owner slots. -/
theorem seven_draw_threshold (c : ℕ)
    (h : 7 * c^2 ≤ 6 * (c^2 + 127*c)) : c ≤ 762 := by
  by_cases hc : c = 0
  · omega
  have hsq : c*c ≤ 762*c := by nlinarith only [h]
  by_contra! hh
  have hmul := Nat.mul_lt_mul_of_pos_right hh (Nat.pos_of_ne_zero hc)
  exact (not_lt_of_ge hsq) hmul

#print axioms support_cauchy
#print axioms seven_draw_threshold
end FranklHeightSixPrivate
