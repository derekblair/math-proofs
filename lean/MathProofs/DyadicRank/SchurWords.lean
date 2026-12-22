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

def solve (b p : ℕ) : (m : ℕ) → Sq ℕ (2^m) → ℕ × Sq ℕ (2^m)
  | 0, W => (W 0 0, of fun _ _ => (reciprocal b p (W 0 0)).1)
  | m+1, W =>
    let e := halves m
    let X := W.submatrix e e
    let u := solve b p m X.toBlocks₁₁
    let v := solve b p m (complement b p m u.2 X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂)
    let Y := assemble b p m u.2 X.toBlocks₁₂ X.toBlocks₂₁ v.2
    ((times b p u.1 b v.1).1, Y.submatrix e.symm e.symm)

def admissible : (m : ℕ) → Sq (ZMod p) (2^m) → Prop
  | 0, _ => True
  | m+1, W =>
    let X := W.submatrix (halves m) (halves m)
    X.toBlocks₁₁.det ≠ 0 ∧ admissible m X.toBlocks₁₁ ∧
      admissible m (X.toBlocks₂₂ - X.toBlocks₂₁ * X.toBlocks₁₁⁻¹ * X.toBlocks₁₂)

theorem solve_ok (hp : p ≤ 2^b) (m : ℕ) (W : Sq (ZMod p) (2^m))
    (h : admissible m W) :
    (solve b p m (words W)).1 = W.det.val ∧
      (W.det ≠ 0 → (solve b p m (words W)).2 = words W⁻¹) := by
  induction m with
  | zero =>
    rw [solve,det_fin_one]
    refine ⟨rfl, fun hn => ?_⟩
    have hi : W⁻¹ = of fun _ _ => (W 0 0)⁻¹ := by
      apply inv_eq_left_inv
      ext i j
      fin_cases i; fin_cases j
      simp [mul_apply,hn]
    rw [hi]
    ext i j
    exact congrArg Prod.fst (reciprocal_spec b hp _ hn)
  | succ m ih =>
    let e := halves m
    let X := W.submatrix e e
    let A := X.toBlocks₁₁
    let B := X.toBlocks₁₂
    let C := X.toBlocks₂₁
    let D := X.toBlocks₂₂
    let S := D - C * A⁻¹ * B
    change A.det ≠ 0 ∧ admissible m A ∧ admissible m S at h
    obtain ⟨ha,hu,hv⟩ := h
    obtain ⟨h1,h2⟩ := ih A hu
    obtain ⟨h3,h4⟩ := ih S hv
    let := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha)
    have hd := det_fromBlocks₁₁ A B C D
    rw [invOf_eq_nonsing_inv] at hd
    have hx : fromBlocks A B C D = W.submatrix e e := fromBlocks_toBlocks X
    rw [hx,det_submatrix_equiv_self] at hd
    rw [solve]
    change (times b p (solve b p m (words A)).1 b
      (solve b p m (complement b p m (solve b p m (words A)).2
      (words B) (words C) (words D))).1).1 = _ ∧
      (W.det ≠ 0 → (assemble b p m (solve b p m (words A)).2 (words B) (words C)
      (solve b p m (complement b p m (solve b p m (words A)).2
      (words B) (words C) (words D))).2).submatrix e.symm e.symm = _)
    unfold S at h3 h4
    rw [h1,h2 ha,complement_ok hp,h3,times_spec b hp,hd]
    refine ⟨rfl, fun hn => ?_⟩
    have hs := (mul_ne_zero_iff.mp hn).2
    rw [h4 hs,assemble_ok hp m A B C D ha hs,hx,inv_submatrix_equiv]
    ext i j
    simp [words]

end DyadicRank.SevenWords
