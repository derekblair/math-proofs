import MathProofs.DyadicRank.SevenWords
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Block elimination without pivoting. Only the leading child needs a
nonzero determinant to propagate a determinant through a singular node. -/
namespace DyadicRank.SevenWords
open Matrix SevenProduct Bits
variable {p b n : ℕ} [Fact p.Prime]

def complement (b p m : ℕ) (E B C D : Sq ℕ (2^m)) :=
  sub b p D (mul b p m (mul b p m C E) B)

def assemble (b p m : ℕ) (E B C F : Sq ℕ (2^m)) :=
  let t := mul b p m
  let X := t (t E B) F
  let Y := t C E
  fromBlocks (add b p E (t X Y)) (sub b p 0 X) (sub b p 0 (t F Y)) F

theorem complement_ok (hp : p ≤ 2^b) (m : ℕ) (E B C D : Sq (ZMod p) (2^m)) :
    complement b p m (words E) (words B) (words C) (words D) =
      words (D - C * E * B) := by
  simp only [complement,mul_ok hp,sub_ok hp]

theorem assemble_ok (hp : p ≤ 2^b) (m : ℕ) (A B C D : Sq (ZMod p) (2^m))
    (ha : A.det ≠ 0) (hs : (D - C * A⁻¹ * B).det ≠ 0) :
    assemble b p m (words A⁻¹) (words B) (words C) (words (D - C * A⁻¹ * B)⁻¹) =
      words (fromBlocks A B C D)⁻¹ := by
  let := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha)
  rw [← invOf_eq_nonsing_inv A] at hs
  let := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hs)
  let := fromBlocks₁₁Invertible A B C D
  have h := invOf_fromBlocks₁₁_eq A B C D
  simp only [invOf_eq_nonsing_inv] at h
  have hz : (0 : Sq ℕ (2^m)) = words (0 : Sq (ZMod p) (2^m)) := by ext; simp [words]
  simp only [h,assemble,hz,mul_ok hp,add_ok hp,sub_ok hp,zero_sub,Matrix.mul_assoc]
  ext (i|i) (j|j) <;> rfl

end DyadicRank.SevenWords
