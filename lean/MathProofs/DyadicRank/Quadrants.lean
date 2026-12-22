import MathProofs.DyadicRank.FastSchur
import Mathlib.LinearAlgebra.Trace

/-! Unrestricted inner inversion. A pivot can have any rank, including zero. -/
namespace DyadicRank.Quadrants
open Matrix SevenProduct
variable {K : Type} [Field K] {n : ℕ}

def residual (A X : Block K n) := A - A * X * A

def combine (A X Y : Block K n) := X + (1 - X*A) * Y * (1 - A*X)

theorem extend (A X Y : Block K n)
    (h : residual A X * Y * residual A X = residual A X) :
    A * combine A X Y * A = A := by
  have e : A * combine A X Y * A = A*X*A + residual A X * Y * residual A X := by
    unfold combine residual
    noncomm_ring
  rw [e,h,residual,add_sub_cancel]

def stage (f : Sq K n → Sq K n) (A : Block K n) :=
  let X := fromBlocks (f A.toBlocks₁₁) 0 0 0
  let B := residual A X
  let Y := fromBlocks 0 0 (f B.toBlocks₁₂) 0
  let C := residual B Y
  let Z := fromBlocks 0 (f C.toBlocks₂₁) 0 0
  let D := residual C Z
  let W := fromBlocks 0 0 0 (f D.toBlocks₂₂)
  combine A X (combine B Y (combine C Z W))

theorem stage_ok (f : Sq K n → Sq K n) (hf : ∀ x, x * f x * x = x)
    (A : Block K n) : A * stage f A * A = A := by
  rw [← fromBlocks_toBlocks A]
  unfold stage
  apply extend
  apply extend
  apply extend
  simp only [residual,sub_eq_add_neg,fromBlocks_multiply,fromBlocks_neg,fromBlocks_add,
    toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,hf,add_neg_cancel,neg_zero]

noncomputable def solve : (m : ℕ) → Sq K (2^m) → Sq K (2^m)
  | 0, A => Matrix.of fun i j => (A i j)⁻¹
  | m+1, A =>
    let e := halves m
    (stage (solve m) (A.submatrix e e)).submatrix e.symm e.symm

theorem solve_ok (m : ℕ) (A : Sq K (2^m)) : A * solve m A * A = A := by
  induction m with
  | zero =>
    ext i j
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    simp [hi,hj,solve,Matrix.mul_apply]
  | succ m ih =>
    have h := congrArg (fun X : Block K (2^m) =>
      X.submatrix (halves m).symm (halves m).symm)
      (stage_ok _ ih (A.submatrix (halves m) (halves m)))
    rw [← submatrix_mul_equiv _ _ _ (halves m).symm, ← submatrix_mul_equiv _ _ _ (halves m).symm] at h
    simpa only [solve,submatrix_submatrix,Equiv.self_comp_symm,
      submatrix_id_id] using h

theorem projector_trace (A G : Sq K n) (h : A*G*A = A) :
    (A*G).trace = (A.rank : K) := by
  have hp : LinearMap.IsProj A.mulVecLin.range (A*G).toLin' := by
    constructor
    · intro x
      exact ⟨G *ᵥ x, mulVec_mulVec x A G⟩
    · rintro _ ⟨x,rfl⟩
      change (A*G) *ᵥ A *ᵥ x = A *ᵥ x
      rw [mulVec_mulVec,h]
  have ht := hp.trace
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))] at ht
  simpa [-Matrix.toLin'_mul,rank] using ht

theorem inverse (m : ℕ) (A : Sq K (2^m)) (h : A.det ≠ 0) :
    solve m A = A⁻¹ := by
  have e := congrArg (fun X => A⁻¹ * X) (solve_ok m A)
  simp only [← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mul] at e
  exact (inv_eq_left_inv e).symm

end DyadicRank.Quadrants
