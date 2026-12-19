import MathProofs.DyadicRank.TaggedBlock
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! The mixed term inside the fourth trace of the whole host block. -/
namespace DyadicCycleCount
open Matrix Finset

variable {L R : Type} [Fintype L] [Fintype R]

private theorem blocks_trace (X : Matrix L L ℚ) (B : Matrix L R ℚ)
    (C : Matrix R L ℚ) (Y : Matrix R R ℚ) :
    trace (fromBlocks X B C Y) = trace X + trace Y := by
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks]

private theorem rotate {P Q : Type} [Fintype P] [Fintype Q]
    (a : Matrix L R ℚ) (b : Matrix R P ℚ) (c : Matrix P Q ℚ) (d : Matrix Q L ℚ) :
    trace (a * (b * (c * d))) = trace (b * (c * (d * a))) := by
  rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]

private theorem pairing (U W : Matrix L R ℚ) :
    trace (U * Wᵀ) = ∑ i, ∑ j, U i j * W i j := by
  simp [Matrix.trace, Matrix.mul_apply]

variable [DecidableEq L] [DecidableEq R]

private theorem expand_fourth (X : Matrix L L ℚ) (B : Matrix L R ℚ)
    (C : Matrix R L ℚ) (Y : Matrix R R ℚ) :
    trace (fromBlocks X B C Y ^ 4) =
      trace (X ^ 4) + trace (Y ^ 4) +
      4 * (trace (X * B * (C * X)) + trace (B * Y * (Y * C)) + trace (X * B * (Y * C))) +
      2 * trace ((B * C) ^ 2) := by
  simp only [show 4 = 2 + 2 from rfl, pow_add, pow_two, fromBlocks_multiply,
    blocks_trace, Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_assoc]
  simp only [rotate X X B C, rotate B C X X, rotate C X X B,
    rotate B Y C X, rotate C X B Y, rotate Y C X B, rotate Y C B Y,
    rotate C B C B, rotate C B Y Y, rotate Y Y C B]
  ring

/-- The two child traces plus the squared products, mixed term and cut trace. -/
theorem fourth_trace (X : Matrix L L ℚ) (B : Matrix L R ℚ) (Y : Matrix R R ℚ)
    (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    trace (fromBlocks X B Bᵀ Y ^ 4) =
      trace (X ^ 4) + trace (Y ^ 4) +
      4 * ((∑ i, ∑ j, (X * B) i j * (X * B) i j) +
           (∑ i, ∑ j, (B * Y) i j * (B * Y) i j) +
           (∑ i, ∑ j, (X * B) i j * (B * Y) i j)) +
      2 * trace ((B * Bᵀ) ^ 2) := by
  rw [expand_fourth, ← pairing, ← pairing, ← pairing]
  simp only [Matrix.transpose_mul, hX, hY]

end DyadicCycleCount
