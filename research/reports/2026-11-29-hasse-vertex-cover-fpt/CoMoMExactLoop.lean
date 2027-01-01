import Mathlib

namespace CoMoMExactLoop
open Matrix
variable {I : Type*} [DecidableEq I] [Fintype I]

/-- Adjugate solve with ordinary rational arithmetic. Its order is bounded
by the parameter; the code need not rely on a nonconstructive solver. -/
def solve (A : Matrix I I ℚ) (b : I → ℚ) : I → ℚ :=
  ((A.det)⁻¹ • A.adjugate).mulVec b

theorem solve_exact (A : Matrix I I ℚ) (hA : A.det ≠ 0)
    (b v : I → ℚ) (h : A.mulVec v = b) :
    solve A b = v := by
  unfold solve
  rw [← h, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.adjugate_mul,
    smul_smul, inv_mul_cancel₀ hA, one_smul, Matrix.one_mulVec]

/-- Active population loop for a fixed nonsingular coefficient matrix.
The right side includes the exact unreplicated entries from the preceding state. -/
def run (A : Matrix I I ℚ) (rhs : ℕ → (I → ℚ) → (I → ℚ))
    (init : I → ℚ) : ℕ → I → ℚ
  | 0 => init
  | k+1 => solve A (rhs k (run A rhs init k))

theorem run_exact (A : Matrix I I ℚ) (hA : A.det ≠ 0)
    (rhs : ℕ → (I → ℚ) → (I → ℚ))
    (init : I → ℚ) (target : ℕ → I → ℚ)
    (h₀ : init = target 0)
    (hstep : ∀ k, A.mulVec (target (k+1)) = rhs k (target k)) :
    ∀ k, run A rhs init k = target k := by
  intro k
  induction k with
  | zero => exact h₀
  | succ k ih =>
    rw [run, ih]
    exact solve_exact A hA _ _ (hstep k)

#print axioms solve_exact
#print axioms run_exact
end CoMoMExactLoop
