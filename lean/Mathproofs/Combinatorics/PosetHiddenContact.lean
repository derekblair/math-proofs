import Mathlib

namespace PosetHiddenContact

private def Good (a b : ℕ) : Prop :=
  Nat.fib (a + b + 5) ≤ 13 * Nat.fib (a + 1) * Nat.fib (b + 1)

private theorem step (a b : ℕ) (h₀ : Good a b) (h₁ : Good (a + 1) b) :
    Good (a + 2) b := by
  unfold Good at h₀ h₁ ⊢
  have e₀ : (a + 2) + b + 5 = (a + b + 5) + 2 := by omega
  have e₁ : (a + 1) + b + 5 = (a + b + 5) + 1 := by omega
  have e₂ : (a + 2) + 1 = (a + 1) + 2 := by omega
  calc
    Nat.fib ((a + 2) + b + 5) =
        Nat.fib (a + b + 5) + Nat.fib ((a + 1) + b + 5) := by
      rw [e₀, e₁, Nat.fib_add_two (n := a + b + 5)]
    _ ≤ (13 * Nat.fib (a + 1) * Nat.fib (b + 1)) +
        (13 * Nat.fib ((a + 1) + 1) * Nat.fib (b + 1)) :=
      Nat.add_le_add h₀ h₁
    _ = 13 * (Nat.fib (a + 1) + Nat.fib ((a + 1) + 1)) * Nat.fib (b + 1) := by
      ring
    _ = 13 * Nat.fib ((a + 2) + 1) * Nat.fib (b + 1) := by
      rw [e₂, Nat.fib_add_two (n := a + 1)]

private theorem sym (a b : ℕ) (h : Good a b) : Good b a := by
  unfold Good at h ⊢
  have e : b + a + 5 = a + b + 5 := by omega
  rw [e]
  calc
    Nat.fib (a + b + 5) ≤ 13 * Nat.fib (a + 1) * Nat.fib (b + 1) := h
    _ = 13 * Nat.fib (b + 1) * Nat.fib (a + 1) := by ring

private theorem row (b : ℕ) (h₀ : Good 0 b) (h₁ : Good 1 b) (a : ℕ) : Good a b :=
  Nat.twoStepInduction (motive := fun i => Good i b) h₀ h₁
    (fun i hi hi' => step i b hi hi') a

/-- Fibonacci arithmetic behind the sharp contact bound between hidden fibers. -/
theorem fib_contact (a b : ℕ) :
    Nat.fib (a + b + 5) ≤ 13 * Nat.fib (a + 1) * Nat.fib (b + 1) := by
  have h₀₀ : Good 0 0 := by unfold Good; decide
  have h₀₁ : Good 0 1 := by unfold Good; decide
  have h₁₀ : Good 1 0 := by unfold Good; decide
  have h₁₁ : Good 1 1 := by unfold Good; decide
  exact row b
    (sym b 0 (row 0 h₀₀ h₁₀ b))
    (sym b 1 (row 1 h₀₁ h₁₁ b)) a

theorem sharp_witness :
    Nat.fib 7 = 13 * Nat.fib 2 * Nat.fib 2 := by decide

#print axioms fib_contact
#print axioms sharp_witness

end PosetHiddenContact
