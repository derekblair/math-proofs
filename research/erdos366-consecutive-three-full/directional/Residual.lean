import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace Erdos366Directional

/-- The only powerful exponent patterns of total multiplicity ≤ 4 are
all even, or one exponent three. This justifies the residual
perfect-square/perfect-cube decision after small factors are stripped. -/
theorem residual_exponents {P : Type*} (s : Finset P) (f : P → ℕ)
    (hp : ∀ p ∈ s, 2 ≤ f p)
    (hs : (∑ p ∈ s, f p) ≤ 4) :
    (∀ p ∈ s, 2 ∣ f p) ∨ (∀ p ∈ s, 3 ∣ f p) := by
  classical
  by_cases h : ∀ p ∈ s, 2 ∣ f p
  · exact Or.inl h
  · push_neg at h
    obtain ⟨p, hps, hpodd⟩ := h
    have hple : f p ≤ 4 := (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hps).trans hs
    have hp3 : f p = 3 := by
      have := hp p hps
      omega
    right
    intro t ht
    by_cases htp : t = p
    · simp [htp,hp3]
    · have hsum : f p + f t ≤ ∑ a ∈ s, f a := by
        calc
          f p + f t = ∑ a ∈ ({p,t} : Finset P), f a := by
            simp [Ne.symm htp]
          _ ≤ ∑ a ∈ s, f a := Finset.sum_le_sum_of_subset_of_nonneg
            (by simp [Finset.insert_subset_iff,hps,ht]) (fun _ _ _ => Nat.zero_le _)
      have := hp t ht
      omega

theorem endpoint_not_cubefull :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ 10^26 + 1 ∧ ¬ p^3 ∣ 10^26 + 1 := by
  refine ⟨101, ?_, ?_, ?_⟩ <;> decide

theorem no_five_large_residual_factors (B : ℕ) (hb : 0 < B) (xs : List ℕ)
    (hl : ∀ p ∈ xs, B < p) (hp : xs.prod ≤ B^5) : xs.length < 5 := by
  have aux : ∀ ys : List ℕ, (∀ p ∈ ys, B < p) → (B+1)^ys.length ≤ ys.prod := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      intro h
      rw [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h a (by simp)) (ih (by
        intro p hmem
        exact h p (by simp [hmem])))
  by_contra h
  have hlen : 5 ≤ xs.length := by omega
  have huv : B^5 < (B+1)^5 := Nat.pow_lt_pow_left (by omega) (by decide)
  have huv2 : (B+1)^5 ≤ (B+1)^xs.length := Nat.pow_le_pow_right (by omega) hlen
  have := aux xs hl
  omega

end Erdos366Directional

#print axioms Erdos366Directional.residual_exponents
#print axioms Erdos366Directional.endpoint_not_cubefull
#print axioms Erdos366Directional.no_five_large_residual_factors
