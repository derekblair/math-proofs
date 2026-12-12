import Mathlib

open scoped BigOperators
namespace BoundedFibreDegree

/-- The total mass of a nonnegative parameter bounds total monomial
degree even without homogeneity of the integer configuration. -/
theorem degree_le_total {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ι → κ → ℕ) (u : κ → ℕ) (b : ι → ℕ)
    (fib : ∀ i, (∑ j, A i j * u j)=b i)
    (pos : ∀ j, ∃ i, 1 ≤ A i j) :
    (∑ j, u j) ≤ ∑ i, b i := by
  calc
    (∑ j, u j) ≤ ∑ j, ∑ i, A i j * u j := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨i,hi⟩ := pos j
      calc
        u j ≤ A i j * u j := by simpa using Nat.mul_le_mul_right (u j) hi
        _ ≤ ∑ t, A t j * u j :=
          Finset.single_le_sum (fun a _ => Nat.zero_le (A a j * u j)) (Finset.mem_univ i)
    _ = ∑ i, ∑ j, A i j * u j := Finset.sum_comm
    _ = ∑ i, b i := by simp only [fib]

#print axioms degree_le_total
end BoundedFibreDegree
