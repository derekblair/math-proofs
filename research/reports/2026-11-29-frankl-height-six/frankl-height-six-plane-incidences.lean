import Mathlib

namespace FranklPlaneMoment

open scoped BigOperators

/-- Degree and common degree of finite incidence data, in exact real arithmetic. -/
def indicator {X P : Type*} (r : X → P → Prop) [DecidableRel r] (x : X) (p : P) : ℝ :=
  if r x p then 1 else 0

theorem square_incidence_identity {X P : Type*} (S : Finset X) (A : Finset P)
    (r : X → P → Prop) [DecidableRel r] :
    (∑ x ∈ S, (∑ p ∈ A, indicator r x p)^2) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ x ∈ S, indicator r x p * indicator r x q := by
  simp only [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Finset.sum_comm

theorem square_sum_le_card_mul_square_sum {X : Type*} (S : Finset X) (f : X → ℝ) :
    (∑ x ∈ S, f x)^2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x)^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := f)
    (f := fun _ => (1:ℝ)) (g := fun x => (f x)^2) S
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
  simpa using h

theorem second_moment_joint_lower {X P : Type*} (S : Finset X) (A : Finset P)
    (r : X → P → Prop) [DecidableRel r] :
    (∑ p ∈ A, ∑ x ∈ S, indicator r x p)^2 ≤
      (S.card : ℝ) * ∑ p ∈ A, ∑ q ∈ A, ∑ x ∈ S, indicator r x p * indicator r x q := by
  have h := square_sum_le_card_mul_square_sum S (fun x => ∑ p ∈ A, indicator r x p)
  rw [square_incidence_identity S A r, Finset.sum_comm] at h
  exact h

#print axioms square_incidence_identity
#print axioms second_moment_joint_lower
end FranklPlaneMoment
