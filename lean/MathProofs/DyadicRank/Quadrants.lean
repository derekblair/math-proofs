import MathProofs.DyadicRank.FastSchur
import Mathlib.LinearAlgebra.Trace
import MathProofs.DyadicRank.WordSum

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

namespace DyadicRank.Quadrants
open Matrix SevenProduct SevenWords
variable {p b m : ℕ} [Fact p.Prime]

def liftOp (m : ℕ) (f : Sq ℕ (2^(m+1)) → Sq ℕ (2^(m+1)) → Sq ℕ (2^(m+1)))
    (A B : Block ℕ (2^m)) :=
  let e := halves m
  (f (A.submatrix e.symm e.symm) (B.submatrix e.symm e.symm)).submatrix e e

variable (T : Kernel)

theorem mul_ok (ht : Correct T p) (A B : Block (ZMod p) (2^m)) :
    liftOp m (T (m+1)) (words A) (words B) = words (A*B) := by
  let e := halves m
  change (T _ (words (A.submatrix e.symm e.symm))
    (words (B.submatrix e.symm e.symm))).submatrix e e = _
  rw [ht,submatrix_mul_equiv]
  ext i j
  simp [words]

def diff (b p m : ℕ) := liftOp m (SevenWords.sub b p)
def plus (b p m : ℕ) := liftOp m (SevenWords.add b p)

theorem diff_ok (hp : p ≤ 2^b) (A B : Block (ZMod p) (2^m)) :
    diff b p m (words A) (words B) = words (A-B) := by
  let e := halves m
  change (SevenWords.sub b p (words (A.submatrix e.symm e.symm))
    (words (B.submatrix e.symm e.symm))).submatrix e e = _
  rw [sub_ok hp]
  ext i j
  simp [words]

theorem plus_ok (hp : p ≤ 2^b) (A B : Block (ZMod p) (2^m)) :
    plus b p m (words A) (words B) = words (A+B) := by
  let e := halves m
  change (SevenWords.add b p (words (A.submatrix e.symm e.symm))
    (words (B.submatrix e.symm e.symm))).submatrix e e = _
  rw [add_ok hp]
  ext i j
  simp [words]

def resW (b p m : ℕ) (A X : Block ℕ (2^m)) :=
  let t := liftOp m (T (m+1))
  diff b p m A (t (t A X) A)

def joinW (b p m : ℕ) (A X Y : Block ℕ (2^m)) :=
  let t := liftOp m (T (m+1))
  plus b p m X (t (t (diff b p m 1 (t X A)) Y) (diff b p m 1 (t A X)))

theorem res_ok (ht : Correct T p) (hp : p ≤ 2^b) (A X : Block (ZMod p) (2^m)) :
    resW T b p m (words A) (words X) = words (residual A X) := by
  simp only [resW,mul_ok T ht,diff_ok hp,residual]

theorem join_ok (ht : Correct T p) (hp : p ≤ 2^b) (A X Y : Block (ZMod p) (2^m)) :
    joinW T b p m (words A) (words X) (words Y) = words (combine A X Y) := by
  have ho : (1 : Block ℕ (2^m)) = words (1 : Block (ZMod p) (2^m)) := by
    ext i j
    simp [words,Matrix.one_apply,apply_ite ZMod.val,ZMod.val_one'' (Fact.out : p.Prime).ne_one]
  unfold joinW
  rw [ho]
  simp only [mul_ok T ht,diff_ok hp,plus_ok hp,combine]

def run (b p : ℕ) : (m : ℕ) → Sq ℕ (2^m) → Sq ℕ (2^m)
  | 0, A =>
    let a := A 0 0
    of fun _ _ => if a = 0 then 0 else (Bits.reciprocal b p a).1
  | m+1, A =>
    let e := halves m
    let H := A.submatrix e e
    let f := run b p m
    let X := fromBlocks (f H.toBlocks₁₁) 0 0 0
    let B := resW T b p m H X
    let Y := fromBlocks 0 0 (f B.toBlocks₁₂) 0
    let C := resW T b p m B Y
    let Z := fromBlocks 0 (f C.toBlocks₂₁) 0 0
    let D := resW T b p m C Z
    let W := fromBlocks 0 0 0 (f D.toBlocks₂₂)
    let j := joinW T b p m
    (j H X (j B Y (j C Z W))).submatrix e.symm e.symm

omit [Fact p.Prime] in
theorem pack {n : ℕ} (A B C D : Sq (ZMod p) n) :
    fromBlocks (words A) (words B) (words C) (words D) = words (fromBlocks A B C D) := by
  ext (i|i) (j|j) <;> rfl

theorem run_ok (ht : Correct T p) (hp : p ≤ 2^b) (m : ℕ) (A : Sq (ZMod p) (2^m)) :
    run T b p m (words A) = words (Quadrants.solve m A) := by
  induction m with
  | zero =>
    rw [run,Quadrants.solve]
    ext i j
    fin_cases i; fin_cases j
    by_cases h : A 0 0 = 0
    · simp [words,h]
    · simp [words,h,Bits.reciprocal_spec b hp _ h]
  | succ m ih =>
    have hz : (0 : Sq ℕ (2^m)) = words (0 : Sq (ZMod p) (2^m)) := by ext; simp [words]
    have he : (words A).submatrix (halves m) (halves m) =
        words (A.submatrix (halves m) (halves m)) := rfl
    have h₁ (B : Block (ZMod p) (2^m)) : (words B).toBlocks₁₁ = words B.toBlocks₁₁ := rfl
    have h₂ (B : Block (ZMod p) (2^m)) : (words B).toBlocks₁₂ = words B.toBlocks₁₂ := rfl
    have h₃ (B : Block (ZMod p) (2^m)) : (words B).toBlocks₂₁ = words B.toBlocks₂₁ := rfl
    have h₄ (B : Block (ZMod p) (2^m)) : (words B).toBlocks₂₂ = words B.toBlocks₂₂ := rfl
    simp only [run,he,hz,h₁,h₂,h₃,h₄,ih,pack,res_ok T ht hp,join_ok T ht hp]
    rfl

def measure (b p m : ℕ) (A : Sq ℕ (2^m)) :=
  let P := T m A (run T b p m A)
  WordSieve.collect b p ((List.finRange (2^m)).map fun i => (P i i,0))

theorem measure_ok (ht : Correct T p) (hp : p ≤ 2^b) (m : ℕ) (A : Sq (ZMod p) (2^m)) :
    measure T b p m (words A) = (A.rank % p,2^m * WordSieve.addCost b) := by
  rw [measure,run_ok T ht hp,ht]
  let P := A * Quadrants.solve m A
  have h := WordSieve.collect_spec b hp (fun i => P i i) 0
    (fun i => ((P i i).val,0)) (fun _ => rfl) (List.finRange (2^m))
  have hs : ((List.finRange (2^m)).map fun i => P i i).sum = P.trace := by
    simp [List.finRange,Matrix.trace,Fin.sum_ofFn]
  rw [hs,show P.trace = _ from projector_trace _ _ (solve_ok m A),ZMod.val_natCast,
    List.length_finRange,zero_add] at h
  exact h

theorem exact_rank (ht : Correct T p) (hp : p ≤ 2^b) (m : ℕ) (A : Sq (ZMod p) (2^m))
    (hn : 2^m < p) : (measure T b p m (words A)).1 = A.rank := by
  have h := A.rank_le_card_width
  rw [Fintype.card_fin] at h
  rw [measure_ok T ht hp,Nat.mod_eq_of_lt (h.trans_lt hn)]

open Rank48
/-- Three residuals and three joins. Each pair fits one seven-product layer
at the parent dimension. The scalar leaf reserves a zero test and inverse. -/
def work (b : ℕ) : ℕ → ℕ
  | 0 => (2*b+1)*price b
  | m+1 => 4*work b m + 3*layer b (m+1)

theorem even_work (b j : ℕ) :
    work b (2*j) ≤ (2*b+12000)*48^j*price b := by
  induction j with
  | zero =>
    simp only [work,pow_zero,mul_one]
    gcongr
    omega
  | succ j ih =>
    have h := layer_le b (2*j+1) (j+1) (by omega)
    have k := layer_le b (2*j+2) (j+1) (by omega)
    rw [show 2*(j+1) = 2*j+2 by omega,work,work,pow_succ]
    rw [pow_succ] at h k
    linarith [Nat.zero_le (b*48^j*price b),Nat.zero_le (48^j*price b)]

theorem total_work (b m : ℕ) :
    work b m + layer b m ≤ (8*b+148000)*48^(m/2)*price b := by
  let j := m/2
  change _ ≤ (8*b+148000)*48^j*price b
  rcases show m = 2*j ∨ m = 2*j+1 by unfold j; omega with h|h
  · rw [h]
    linarith [even_work b j,layer_le b (2*j) j le_rfl,Nat.zero_le (b*48^j*price b),
      Nat.zero_le (48^j*price b)]
  · have k := layer_le b (2*j+1) (j+1) (by omega)
    rw [pow_succ] at k
    rw [h,work]
    linarith [even_work b j,Nat.zero_le (48^j*price b)]

end DyadicRank.Quadrants
