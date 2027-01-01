import MathProofs.DyadicRank.RankSetup
import MathProofs.DyadicRank.FastSchur
import Mathlib.LinearAlgebra.Trace
import MathProofs.DyadicRank.WordSum
import Mathlib.Data.Matrix.ColumnRowPartitioned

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

namespace DyadicRank.Quadrants
open Matrix SevenProduct
variable {K : Type} [Field K] {n : ℕ}

theorem split_rank (A X : Block K n) (h : X*A*X = X) :
    A.rank = X.rank + (residual A X).rank := by
  let U := (A*X).mulVecLin.range
  let V := (residual A X).mulVecLin.range
  have hu : (A*X).rank = X.rank := by
    refine le_antisymm (rank_mul_le_right _ _) ?_
    have hh := rank_mul_le_right X (A*X)
    rwa [← Matrix.mul_assoc,h] at hh
  have hs : U ⊔ V = A.mulVecLin.range := by
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨x,rfl⟩
        exact ⟨X *ᵥ x,mulVec_mulVec x A X⟩
      · rintro _ ⟨x,rfl⟩
        refine ⟨x - X *ᵥ A *ᵥ x,?_⟩
        simp only [mulVecLin_apply,residual,sub_mulVec,mulVec_sub,mulVec_mulVec,Matrix.mul_assoc]
    · rintro _ ⟨x,rfl⟩
      apply Submodule.mem_sup.mpr
      refine ⟨_,⟨A *ᵥ x,rfl⟩,_,⟨x,rfl⟩,?_⟩
      simp only [mulVecLin_apply,residual,sub_mulVec,mulVec_mulVec,add_sub_cancel]
  have hi : U ⊓ V = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨⟨x,hx⟩,⟨z,hz⟩⟩ := hy
    have e : (A*X) *ᵥ y = y := by
      rw [← hx,mulVecLin_apply,mulVec_mulVec,← Matrix.mul_assoc,
        Matrix.mul_assoc A X A,Matrix.mul_assoc A (X*A),h]
    have f : A*X*residual A X = 0 := by
      rw [residual,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc A X A,Matrix.mul_assoc A (X*A),h,Matrix.mul_assoc,sub_self]
    change y = 0
    nth_rw 1 [← e]
    rw [← hz,mulVecLin_apply,mulVec_mulVec,f,zero_mulVec]
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hs,hi,finrank_bot,add_zero] at he
  rw [← hu]
  exact he

theorem reflexive (A X Y : Block K n) (hx : X*A*X = X)
    (hy : Y*residual A X*Y = Y) : combine A X Y*A*combine A X Y = combine A X Y := by
  let L := 1-X*A
  let R := 1-A*X
  have hl : X*A*L = 0 := by
    change X*A*(1-X*A) = 0
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hx,sub_self]
  have hr : R*A*X = 0 := by
    change (1-A*X)*A*X = 0
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc A X A,
      Matrix.mul_assoc A (X*A),hx,sub_self]
  have he : R*A*L = residual A X := by
    unfold L R residual
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc A X A,Matrix.mul_assoc A (X*A),hl,
      Matrix.mul_zero,sub_zero,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc]
  change (X+L*Y*R)*A*(X+L*Y*R) = X+L*Y*R
  calc
    _ = X*A*X + X*A*L*Y*R + L*Y*(R*A*X) + L*(Y*(R*A*L)*Y)*R := by noncomm_ring
    _ = _ := by rw [hx,hl,hr,he,hy]; simp

theorem stage_ref (f : Sq K n → Sq K n) (hf : ∀ x, f x * x * f x = f x)
    (A : Block K n) : stage f A * A * stage f A = stage f A := by
  rw [← fromBlocks_toBlocks A]
  unfold stage
  apply reflexive
  case hx => simp [fromBlocks_multiply,hf]
  apply reflexive
  case hx => simp [residual,sub_eq_add_neg,fromBlocks_multiply,fromBlocks_neg,fromBlocks_add,hf]
  apply reflexive <;>
    simp [residual,sub_eq_add_neg,fromBlocks_multiply,fromBlocks_neg,fromBlocks_add,hf]

theorem solve_ref (m : ℕ) (A : Sq K (2^m)) :
    solve m A * A * solve m A = solve m A := by
  induction m with
  | zero =>
    ext i j
    fin_cases i; fin_cases j
    simp [solve,Matrix.mul_apply]
    by_cases h : A 0 0 = 0 <;> simp [h]
  | succ m ih =>
    have h := congrArg (fun X : Block K (2^m) =>
      X.submatrix (halves m).symm (halves m).symm)
      (stage_ref _ ih (A.submatrix (halves m) (halves m)))
    rw [← submatrix_mul_equiv _ _ _ (halves m).symm,
      ← submatrix_mul_equiv _ _ _ (halves m).symm] at h
    simpa only [solve,submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] using h

theorem solve_rank (m : ℕ) (A : Sq K (2^m)) : (solve m A).rank = A.rank := by
  have bound (X Y : Sq K (2^m)) (h : X * Y * X = X) : X.rank ≤ Y.rank := by
    have k := (rank_mul_le_left (X*Y) X).trans (rank_mul_le_right X Y)
    rwa [h] at k
  exact le_antisymm (bound _ _ (solve_ref m A)) (bound _ _ (solve_ok m A))

theorem pad_rank (A : Sq K n) (i j : Bool) :
    let L : Matrix (Fin n ⊕ Fin n) (Fin n) K := if i then fromRows 1 0 else fromRows 0 1
    let R : Matrix (Fin n) (Fin n ⊕ Fin n) K := if j then fromCols 1 0 else fromCols 0 1
    (L*A*R).rank ≤ A.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem pivot₁₁ (m : ℕ) (A : Block K (2^m)) :
    A.rank = A.toBlocks₁₁.rank + (residual A (fromBlocks (solve m A.toBlocks₁₁) 0 0 0)).rank := by
  have h : (fromBlocks (solve m A.toBlocks₁₁) 0 0 0 : Block K (2^m)).rank = A.toBlocks₁₁.rank := by
    rw [← solve_rank m A.toBlocks₁₁]
    apply le_antisymm
    · have u := pad_rank (solve m A.toBlocks₁₁) true true
      simp only [↓reduceIte] at u
      rw [fromRows_mul,fromRows_mul_fromCols] at u
      simpa using u
    · exact rank_submatrix_le (fromBlocks (solve m A.toBlocks₁₁) 0 0 0 : Block K (2^m))
        Sum.inl Sum.inl
  rw [← h]
  apply split_rank
  rw [← fromBlocks_toBlocks A]
  simp [fromBlocks_multiply,solve_ref]

theorem pivot₁₂ (m : ℕ) (A : Block K (2^m)) :
    A.rank = A.toBlocks₁₂.rank + (residual A (fromBlocks 0 0 (solve m A.toBlocks₁₂) 0)).rank := by
  have h : (fromBlocks 0 0 (solve m A.toBlocks₁₂) 0 : Block K (2^m)).rank = A.toBlocks₁₂.rank := by
    rw [← solve_rank m A.toBlocks₁₂]
    apply le_antisymm
    · have u := pad_rank (solve m A.toBlocks₁₂) false true
      simp only [↓reduceIte,Bool.false_eq_true] at u
      rw [fromRows_mul,fromRows_mul_fromCols] at u
      simpa using u
    · exact rank_submatrix_le (fromBlocks 0 0 (solve m A.toBlocks₁₂) 0 : Block K (2^m))
        Sum.inr Sum.inl
  rw [← h]
  apply split_rank
  rw [← fromBlocks_toBlocks A]
  simp [fromBlocks_multiply,solve_ref]

theorem pivot₂₁ (m : ℕ) (A : Block K (2^m)) :
    A.rank = A.toBlocks₂₁.rank + (residual A (fromBlocks 0 (solve m A.toBlocks₂₁) 0 0)).rank := by
  have h : (fromBlocks 0 (solve m A.toBlocks₂₁) 0 0 : Block K (2^m)).rank = A.toBlocks₂₁.rank := by
    rw [← solve_rank m A.toBlocks₂₁]
    apply le_antisymm
    · have u := pad_rank (solve m A.toBlocks₂₁) true false
      simp only [↓reduceIte,Bool.false_eq_true] at u
      rw [fromRows_mul,fromRows_mul_fromCols] at u
      simpa using u
    · exact rank_submatrix_le (fromBlocks 0 (solve m A.toBlocks₂₁) 0 0 : Block K (2^m))
        Sum.inl Sum.inr
  rw [← h]
  apply split_rank
  rw [← fromBlocks_toBlocks A]
  simp [fromBlocks_multiply,solve_ref]

theorem pivot₂₂ (m : ℕ) (A : Block K (2^m)) :
    A.rank = A.toBlocks₂₂.rank + (residual A (fromBlocks 0 0 0 (solve m A.toBlocks₂₂))).rank := by
  have h : (fromBlocks 0 0 0 (solve m A.toBlocks₂₂) : Block K (2^m)).rank = A.toBlocks₂₂.rank := by
    rw [← solve_rank m A.toBlocks₂₂]
    apply le_antisymm
    · have u := pad_rank (solve m A.toBlocks₂₂) false false
      simp only [↓reduceIte,Bool.false_eq_true] at u
      rw [fromRows_mul,fromRows_mul_fromCols] at u
      simpa using u
    · exact rank_submatrix_le (fromBlocks 0 0 0 (solve m A.toBlocks₂₂) : Block K (2^m))
        Sum.inr Sum.inr
  rw [← h]
  apply split_rank
  rw [← fromBlocks_toBlocks A]
  simp [fromBlocks_multiply,solve_ref]

theorem stage_rank (m : ℕ) (H : Block K (2^m)) :
    let X := fromBlocks (solve m H.toBlocks₁₁) 0 0 0
    let B := residual H X
    let Y := fromBlocks 0 0 (solve m B.toBlocks₁₂) 0
    let C := residual B Y
    let Z := fromBlocks 0 (solve m C.toBlocks₂₁) 0 0
    let D := residual C Z
    H.rank = H.toBlocks₁₁.rank + (B.toBlocks₁₂.rank +
      (C.toBlocks₂₁.rank + D.toBlocks₂₂.rank)) := by
  intro X B Y C Z D
  rw [pivot₁₁ m H,pivot₁₂ m B,pivot₂₁ m C,pivot₂₂ m D]
  have h : residual D (fromBlocks 0 0 0 (solve m D.toBlocks₂₂)) = 0 := by
    unfold D Z C Y B X
    rw [← fromBlocks_toBlocks H]
    simp only [residual,sub_eq_add_neg,fromBlocks_multiply,fromBlocks_neg,fromBlocks_add,
      toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,solve_ok,add_neg_cancel,neg_zero,
      fromBlocks_zero]
  rw [h,rank_zero,add_zero]

open SevenWords
def joint (T : Kernel) (b p : ℕ) : (m : ℕ) → Sq ℕ (2^m) → Sq ℕ (2^m) × ℕ
  | 0, A => (run T b p 0 A, if A 0 0 = 0 then 0 else 1)
  | m+1, A =>
    let e := halves m
    let H := A.submatrix e e
    let f := joint T b p m
    let x := f H.toBlocks₁₁
    let X := fromBlocks x.1 0 0 0
    let B := resW T b p m H X
    let y := f B.toBlocks₁₂
    let Y := fromBlocks 0 0 y.1 0
    let C := resW T b p m B Y
    let z := f C.toBlocks₂₁
    let Z := fromBlocks 0 z.1 0 0
    let D := resW T b p m C Z
    let w := f D.toBlocks₂₂
    let W := fromBlocks 0 0 0 w.1
    let j := joinW T b p m
    ((j H X (j B Y (j C Z W))).submatrix e.symm e.symm,x.2+(y.2+(z.2+w.2)))

variable {p b : ℕ} [Fact p.Prime]
theorem joint_ok (T : Kernel) (ht : Correct T p) (hp : p ≤ 2^b)
    (m : ℕ) (A : Sq (ZMod p) (2^m)) :
    joint T b p m (words A) = (words (Quadrants.solve m A),A.rank) := by
  induction m with
  | zero =>
    rw [joint,run_ok T ht hp]
    by_cases h : A 0 0 = 0
    · have ha : A = 0 := by ext i j; fin_cases i; fin_cases j; exact h
      simp [ha,words]
    · have ha : A.det ≠ 0 := by rwa [det_fin_one]
      simp [words,h,rank_of_det_ne_zero ha]
  | succ m ih =>
    have hz : (0 : Sq ℕ (2^m)) = words (0 : Sq (ZMod p) (2^m)) := by ext; simp [words]
    have he : (words A).submatrix (halves m) (halves m) =
        words (A.submatrix (halves m) (halves m)) := rfl
    have h₁ (B : Block (ZMod p) (2^m)) : (words B).toBlocks₁₁ = words B.toBlocks₁₁ := rfl
    have h₂ (B : Block (ZMod p) (2^m)) : (words B).toBlocks₁₂ = words B.toBlocks₁₂ := rfl
    have h₃ (B : Block (ZMod p) (2^m)) : (words B).toBlocks₂₁ = words B.toBlocks₂₁ := rfl
    have h₄ (B : Block (ZMod p) (2^m)) : (words B).toBlocks₂₂ = words B.toBlocks₂₂ := rfl
    simp only [joint,he,hz,h₁,h₂,h₃,h₄,ih,pack,res_ok T ht hp,join_ok T ht hp]
    congr 1
    · exact ((stage_rank m (A.submatrix (halves m) (halves m))).symm.trans
        (rank_submatrix A (halves m) (halves m)))

theorem odd_joint (hp : p ≤ 2^b) (hn : (16 : ZMod p) ≠ 0)
    (m : ℕ) (A : Sq (ZMod p) (2^m)) :
    joint (Rank48.kernel b p (Rank48.generate b p)) b p m (words A) =
      (words (Quadrants.solve m A),A.rank) := by
  rw [Rank48.generate_eq hp hn]
  exact joint_ok _ (fun _ => Rank48.square_ok hp hn) hp m A

theorem binary_joint (m : ℕ) (A : Sq (ZMod 2) (2^m)) :
    joint (fun _ => Rank48.binaryProduct) 1 2 m (words A) =
      (words (Quadrants.solve m A),A.rank) :=
  joint_ok _ (fun _ => Rank48.binaryProduct_ok) (by decide) m A

end DyadicRank.Quadrants

namespace DyadicRank.Quadrants
open SevenWords SevenProduct Matrix
variable {p b n : ℕ} [Fact p.Prime]

def locate (A : Sq ℕ n) :=
  ((List.finRange n) ×ˢ (List.finRange n)).find? fun t => decide (A t.1 t.2 ≠ 0)

theorem located (A : Sq (ZMod p) n) (h : A ≠ 0) :
    ∃ i j, locate (words A) = some (i,j) ∧ A i j ≠ 0 := by
  cases he : locate (words A) with
  | none =>
    apply False.elim
    apply h
    ext i j
    have e := List.find?_eq_none.mp he (i,j) (by simp)
    simpa [words] using e
  | some t =>
    exact ⟨t.1,t.2,rfl,by simpa [words] using List.find?_some he⟩

def patch (b p : ℕ) (W : Sq ℕ n) (i j : Fin n) : Sq ℕ n :=
  of fun x y => if x = j ∧ y = i then (Bits.plus b p (W x y) 1).1 else W x y

theorem patch_words (hp : p ≤ 2^b) (W : Sq (ZMod p) n) (i j : Fin n) :
    patch b p (words W) i j = words (bump W i j) := by
  ext x y
  by_cases hx : x = j <;> by_cases hy : y = i <;>
    simp [patch,words,bump,vecMulVec_apply,hx,hy]
  simpa [ZMod.val_one'' (Fact.out : Nat.Prime p).ne_one] using congrArg Prod.fst (Bits.plus_spec b hp (W j i) 1)

def outer (b p : ℕ) (A U V : Sq ℕ n) (detW : Sq ℕ n → ℕ) : Sq ℕ n :=
  match locate U,locate V with
  | some (i,k),some (l,j) =>
    let t := fun x y => (Bits.times b p x b y).1
    let inv := fun x => (Bits.reciprocal b p x).1
    let c := t (t (detW (patch b p A i j)) (inv (U i k))) (inv (V l j))
    of fun x y => t (t c (U x k)) (V l y)
  | _,_ => 0

theorem outer_ok (hp : p ≤ 2^b) (A G : Sq (ZMod p) n) (ha : A.det = 0)
    (hg : A*G*A = A) (detW : Sq ℕ n → ℕ)
    (hd : ∀ B : Sq (ZMod p) n, detW (words B) = B.det.val) :
    outer b p (words A) (words (1-G*A)) (words (1-A*G)) detW = words A.adjugate := by
  let U := 1-G*A
  let V := 1-A*G
  have hu : U ≠ 0 := by
    intro h
    have e := congrArg Matrix.det (sub_eq_zero.mp h)
    simp [det_mul,ha] at e
  have hv : V ≠ 0 := by
    intro h
    have e := congrArg Matrix.det (sub_eq_zero.mp h)
    simp [det_mul,ha] at e
  obtain ⟨i,k,hi,hu'⟩ := located U hu
  obtain ⟨l,j,hj,hv'⟩ := located V hv
  have h₁ : (fun x => U x k) ᵥ* Aᵀ = 0 := by
    rw [vecMul_transpose]
    funext x
    change (A*U) x k = 0
    rw [show A*U = 0 by unfold U; rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hg,sub_self]]
    rfl
  have h₂ : V l ᵥ* A = 0 := by
    funext y
    change (V*A) l y = 0
    rw [show V*A = 0 by unfold V; rw [Matrix.sub_mul,Matrix.one_mul,hg,sub_self]]
    rfl
  have hc : (bump A i j).det = A.adjugate i j := by
    rw [bump_row,det_updateRow_add,updateRow_eq_self,ha,zero_add,← adjugate_apply]
  rw [outer,hi,hj]
  ext x y
  simp only [patch_words hp,hd,hc]
  simp only [of_apply,words,Matrix.map_apply,
    Bits.reciprocal_spec b hp ((1-G*A) i k) hu',Bits.reciprocal_spec b hp ((1-A*G) l j) hv',
    Bits.times_spec b hp]
  exact congrArg ZMod.val (Bits.singular_outer A _ _ h₁ h₂ i j hu' hv' x y)
end DyadicRank.Quadrants

namespace DyadicRank.Quadrants
open SevenWords SevenProduct Matrix

/-- One lift width for the root and every descendant. The other branch
only totalizes the kernel on dimensions larger than the root. -/
def liftKernel (d : ℕ) : Kernel :=
  let q := Rank48.auxiliary d
  let b := Nat.clog 2 q
  let T := Rank48.generate b q
  fun j => if 2^j ≤ d then Rank48.binary b q T else Rank48.binaryProduct

theorem lift_correct (d : ℕ) : Correct (liftKernel d) 2 := by
  obtain ⟨hq,hl,_⟩ := Rank48.auxiliary_spec d
  let : Fact (Rank48.auxiliary d).Prime := ⟨hq⟩
  have hp := Nat.le_pow_clog (show 1 < 2 by decide) (Rank48.auxiliary d)
  have hn : (16 : ZMod (Rank48.auxiliary d)) ≠ 0 := by
    have ht : ((16:ℕ) : ZMod (Rank48.auxiliary d)).val = 16 := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    norm_num at ht
    intro h
    rw [h,ZMod.val_zero] at ht
    contradiction
  intro j A B
  simp only [liftKernel,Rank48.generate_eq hp hn]
  split
  · exact Rank48.binary_ok hp hn (by omega) A B
  · exact Rank48.binaryProduct_ok A B

def binary (m : ℕ) := joint (liftKernel (2^m)) 1 2 m

theorem binary_ok (m : ℕ) (A : Sq (ZMod 2) (2^m)) :
    binary m (words A) = (words (Quadrants.solve m A), A.rank) :=
  joint_ok _ (lift_correct _) (by decide) m A

def bitDet (m : ℕ) (A : Sq ℕ (2^m)) :=
  if (binary m A).2 = 2^m then 1 else 0

theorem bitDet_ok (m : ℕ) (A : Sq (ZMod 2) (2^m)) : bitDet m (words A) = A.det.val := by
  simp only [bitDet,binary_ok]
  split
  next h =>
    have hn := Pivot.full_det A (by simpa using h)
    have he : A.det.val ≠ 0 := by simpa using hn
    have hl := A.det.val_lt
    omega
  next h =>
    have he : A.det = 0 := by
      by_contra hn
      exact h (by simpa using rank_of_det_ne_zero hn)
    simp [he]

def bitAll (m : ℕ) (A : Sq ℕ (2^m)) :=
  let r := binary m A
  if r.2 = 2^m then (1,r.2,r.1)
  else
    let U := SevenWords.sub 1 2 1 (liftKernel (2^m) m r.1 A)
    let V := SevenWords.sub 1 2 1 (liftKernel (2^m) m A r.1)
    (0,r.2,outer 1 2 A U V (bitDet m))

theorem bitAll_ok (m : ℕ) (A : Sq (ZMod 2) (2^m)) :
    bitAll m (words A) = (A.det.val,A.rank,words A.adjugate) := by
  have hd := bitDet_ok m A
  simp only [bitDet,binary_ok] at hd
  simp only [bitAll,binary_ok]
  split
  next h =>
    have hn := Pivot.full_det A (by simpa using h)
    have he : A.det = 1 := ZMod.val_injective 2 (by simpa [h,ZMod.val_one'' (by decide : 2 ≠ 1)] using hd.symm)
    rw [inverse m A hn,Bits.adjugate_eq_det_smul_inv A hn,he,one_smul]
    rfl
  next h =>
    have he : A.det = 0 := by simpa [h] using hd.symm
    have ho : (1 : Sq ℕ (2^m)) = words (1 : Sq (ZMod 2) (2^m)) := by
      ext i j
      simp [words,Matrix.one_apply,apply_ite ZMod.val,ZMod.val_one'' (by decide : 2 ≠ 1)]
    rw [lift_correct (2^m),lift_correct (2^m),ho,sub_ok (by decide : 2 ≤ 2^1),
      sub_ok (by decide : 2 ≤ 2^1),outer_ok (by decide) A _ he (solve_ok m A) _ (bitDet_ok m),he]
    rfl

end DyadicRank.Quadrants

namespace DyadicRank.Quadrants
open SevenWords Rank48

/-- Reserve two rank runs, the two projector products, and a further
layer for scans and the outer product, at the common lift width. -/
def binaryWork (b m : ℕ) := 2 * (work b m + layer b m)

theorem binaryWork_le (b m : ℕ) :
    binaryWork b m ≤ (16*b+296000)*48^(m/2)*price b := by
  unfold binaryWork
  linarith [total_work b m]

end DyadicRank.Quadrants
