import Mathlib

open Matrix
open scoped Matrix
namespace UnimodularVertex

/-- With a determinant of either sign one, every integral active
right-hand side has an integral solution. This is the arithmetic
certificate used after finding a full active basis at a vertex. -/
theorem closed_integer_system {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (h : A.det=1 ∨ A.det = -1) :
    ∃ x : ι → ℤ, A *ᵥ x=b := by
  rcases h with hp | hn
  · refine ⟨A.cramer b, ?_⟩
    simp [hp]
  · refine ⟨-(A.cramer b), ?_⟩
    rw [Matrix.mulVec_neg,Matrix.mulVec_cramer,hn]
    simp

#print axioms closed_integer_system
end UnimodularVertex
