import Mathlib

namespace CoMoMSupportDescent

/-- If the oracle kills an exact support whenever strict supersets have
vanished, the terminal layer vanishes. This theorem assumes that oracle;
it makes no claim about constructing it from the CoMoM adjoint. -/
theorem terminal_zero_of_support_oracle {A T R : Type*} [Fintype T] [Zero R]
    (weight : A → ℕ) (support : A → Finset T) (M : ℕ) (g : A → R)
    (oracle : ∀ S : Finset T,
      (∀ a, weight a = M → S ⊂ support a → g a = 0) →
        ∀ a, weight a = M → support a = S → g a = 0) :
    ∀ a, weight a = M → g a = 0 := by
  classical
  let N := Fintype.card T
  have h : ∀ k : ℕ, ∀ a, weight a = M → N - (support a).card = k → g a = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a ha hk
      apply oracle (support a) _ a ha rfl
      intro b hb hsb
      have hc := Finset.card_lt_card hsb
      have hbN : (support b).card ≤ N := Finset.card_le_univ _
      have hk' : N - (support b).card < k := by omega
      exact ih _ hk' b hb rfl
  intro a ha
  exact h _ a ha rfl

/-- A homogeneous CE with zero-preserving operators propagates terminal
zero to every lower offset. Each upward step has weight exactly one more. -/
theorem lower_zero_of_terminal_zero {A I R : Type*}
    [Fintype I] [AddCommMonoid R]
    (weight : A → ℕ) (step : A → I → A) (M : ℕ) (g : A → R)
    (D : I → R →+ R)
    (step_weight : ∀ a r, weight (step a r) = weight a + 1)
    (ce : ∀ a, weight a < M → g a = ∑ r, D r (g (step a r)))
    (terminal : ∀ a, weight a = M → g a = 0) :
    ∀ a, weight a ≤ M → g a = 0 := by
  classical
  have h : ∀ k : ℕ, ∀ a, weight a ≤ M → M - weight a = k → g a = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a ha hk
      by_cases hEq : weight a = M
      · exact terminal a hEq
      · have hLt : weight a < M := lt_of_le_of_ne ha hEq
        rw [ce a hLt]
        apply Finset.sum_eq_zero
        intro r _
        have hn := step_weight a r
        have hbound : weight (step a r) ≤ M := by omega
        have hsm : M - weight (step a r) < k := by omega
        rw [ih _ hsm _ hbound rfl, map_zero]
  intro a ha
  exact h _ a ha rfl

/-- Conditional composition: the terminal-support oracle and homogeneous
convolution recurrence together kill the entire truncated kernel. -/
theorem kernel_zero_of_support_oracle {A T I R : Type*}
    [Fintype T] [Fintype I] [AddCommMonoid R]
    (weight : A → ℕ) (support : A → Finset T) (step : A → I → A)
    (M : ℕ) (g : A → R) (D : I → R →+ R)
    (step_weight : ∀ a r, weight (step a r) = weight a + 1)
    (ce : ∀ a, weight a < M → g a = ∑ r, D r (g (step a r)))
    (oracle : ∀ S : Finset T,
      (∀ a, weight a = M → S ⊂ support a → g a = 0) →
        ∀ a, weight a = M → support a = S → g a = 0) :
    ∀ a, weight a ≤ M → g a = 0 :=
  lower_zero_of_terminal_zero weight step M g D step_weight ce
    (terminal_zero_of_support_oracle weight support M g oracle)

#print axioms terminal_zero_of_support_oracle
#print axioms lower_zero_of_terminal_zero
#print axioms kernel_zero_of_support_oracle
end CoMoMSupportDescent
