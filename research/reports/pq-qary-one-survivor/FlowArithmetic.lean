import Mathlib

namespace FlowArithmetic
open Finset

/-- The coverage indicator of an atom in the union and intersection
    obeys submodularity before any probabilities are added. -/
theorem coverage_pair (A B I : Bool) (h : I = true → A = true ∧ B = true) :
    (if A then (1:ℕ) else 0) + (if B then 1 else 0) ≥
      (if A || B then 1 else 0) + (if I then 1 else 0) := by
  cases A <;> cases B <;> cases I <;> simp_all

/-- Diminishing returns in the weighted coverage value oracle. -/
theorem coverage_sum {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (A B I : ι → Bool) (hp : ∀ i ∈ S, 0 ≤ p i)
    (h : ∀ i ∈ S, I i = true → A i = true ∧ B i = true) :
    (∑ i ∈ S, p i*(if A i then 1 else 0)) +
    (∑ i ∈ S, p i*(if B i then 1 else 0)) ≥
    (∑ i ∈ S, p i*(if A i || B i then 1 else 0)) +
    (∑ i ∈ S, p i*(if I i then 1 else 0)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left ?_ (hp i hi)
  have H := coverage_pair (A i) (B i) (I i) (h i hi)
  exact_mod_cast H

theorem ternary_hall_separator :
    ((49/100)^2 : ℚ) < 1/3 ∧
    (1-(1-2/100)^2 : ℚ)=99/2500 ∧ (99/2500 : ℚ)<1/3 := by
  norm_num

#print axioms coverage_sum
#print axioms ternary_hall_separator
end FlowArithmetic
