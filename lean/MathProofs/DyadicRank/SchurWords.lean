import MathProofs.DyadicRank.Singular
import MathProofs.DyadicRank.RowScan
import MathProofs.DyadicRank.SevenWords
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Block elimination without pivoting. Only the leading child needs a
nonzero determinant to propagate a determinant through a singular node. -/
namespace DyadicRank.SevenWords
open Matrix SevenProduct Bits
variable {p b n : ℕ} [Fact p.Prime]

/-- One square multiplier for each dyadic side. -/
abbrev Kernel := (m : ℕ) → Sq ℕ (2^m) → Sq ℕ (2^m) → Sq ℕ (2^m)

variable (K : Kernel)
def Correct (p : ℕ) : Prop :=
  ∀ m (A B : Sq (ZMod p) (2^m)), K m (words A) (words B) = words (A*B)

def complement (b p m : ℕ) (E B C D : Sq ℕ (2^m)) :=
  sub b p D (K m (K m C E) B)

def assemble (b p m : ℕ) (E B C F : Sq ℕ (2^m)) :=
  let t := K m
  let X := t (t E B) F
  let Y := t C E
  fromBlocks (add b p E (t X Y)) (sub b p 0 X) (sub b p 0 (t F Y)) F

theorem complement_ok (hk : Correct K p) (hp : p ≤ 2^b) (m : ℕ) (E B C D : Sq (ZMod p) (2^m)) :
    complement K b p m (words E) (words B) (words C) (words D) =
      words (D - C * E * B) := by
  simp only [complement,show ∀ m (A B : Sq (ZMod p) (2^m)), K m (words A) (words B) = words (A*B) from hk,sub_ok hp]

theorem assemble_ok (hk : Correct K p) (hp : p ≤ 2^b) (m : ℕ) (A B C D : Sq (ZMod p) (2^m))
    (ha : A.det ≠ 0) (hs : (D - C * A⁻¹ * B).det ≠ 0) :
    assemble K b p m (words A⁻¹) (words B) (words C) (words (D - C * A⁻¹ * B)⁻¹) =
      words (fromBlocks A B C D)⁻¹ := by
  let := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha)
  rw [← invOf_eq_nonsing_inv A] at hs
  let := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hs)
  let := fromBlocks₁₁Invertible A B C D
  have h := invOf_fromBlocks₁₁_eq A B C D
  simp only [invOf_eq_nonsing_inv] at h
  have hz : (0 : Sq ℕ (2^m)) = words (0 : Sq (ZMod p) (2^m)) := by ext; simp [words]
  simp only [h,assemble,hz,show ∀ m (A B : Sq (ZMod p) (2^m)), K m (words A) (words B) = words (A*B) from hk,add_ok hp,sub_ok hp,zero_sub,Matrix.mul_assoc]
  ext (i|i) (j|j) <;> rfl

def solve (b p : ℕ) : (m : ℕ) → Sq ℕ (2^m) → ℕ × Sq ℕ (2^m)
  | 0, W => (W 0 0, of fun _ _ => (reciprocal b p (W 0 0)).1)
  | m+1, W =>
    let e := halves m
    let X := W.submatrix e e
    let u := solve b p m X.toBlocks₁₁
    let v := solve b p m (complement K b p m u.2 X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂)
    let Y := assemble K b p m u.2 X.toBlocks₁₂ X.toBlocks₂₁ v.2
    ((times b p u.1 b v.1).1, Y.submatrix e.symm e.symm)

def admissible : (m : ℕ) → Sq (ZMod p) (2^m) → Prop
  | 0, _ => True
  | m+1, W =>
    let X := W.submatrix (halves m) (halves m)
    X.toBlocks₁₁.det ≠ 0 ∧ admissible m X.toBlocks₁₁ ∧
      admissible m (X.toBlocks₂₂ - X.toBlocks₂₁ * X.toBlocks₁₁⁻¹ * X.toBlocks₁₂)

theorem solve_ok (hk : Correct K p) (hp : p ≤ 2^b) (m : ℕ) (W : Sq (ZMod p) (2^m))
    (h : admissible m W) :
    (solve K b p m (words W)).1 = W.det.val ∧
      (W.det ≠ 0 → (solve K b p m (words W)).2 = words W⁻¹) := by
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
    change (times b p (solve K b p m (words A)).1 b
      (solve K b p m (complement K b p m (solve K b p m (words A)).2
      (words B) (words C) (words D))).1).1 = _ ∧
      (W.det ≠ 0 → (assemble K b p m (solve K b p m (words A)).2 (words B) (words C)
      (solve K b p m (complement K b p m (solve K b p m (words A)).2
      (words B) (words C) (words D))).2).submatrix e.symm e.symm = _)
    unfold S at h3 h4
    rw [h1,h2 ha,complement_ok K hk hp,h3,times_spec b hp,hd]
    refine ⟨rfl, fun hn => ?_⟩
    have hs := (mul_ne_zero_iff.mp hn).2
    rw [h4 hs,assemble_ok K hk hp m A B C D ha hs,hx,inv_submatrix_equiv]
    ext i j
    simp [words]

/-- Static charge with a fresh C E in assembly. -/
def solveCost (b : ℕ) : ℕ → ℕ
  | 0 => 2*b*productCost b
  | m+1 => 2*solveCost b m + 7*columns b m + (4*(2^m)^2+1)*price b

theorem solveCost_le (b m : ℕ) :
    solveCost b m ≤ (2*b+11)*7^m*price b := by
  induction m with
  | zero =>
    simp only [solveCost,pow_zero,mul_one]
    unfold price
    gcongr <;> omega
  | succ m ih =>
    rw [solveCost]
    have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 ih)
      (Nat.mul_le_mul_left 7 (columns_le b m))) (le_refl ((4*(2^m)^2+1)*price b))
    apply h.trans
    simp only [← mul_assoc, ← add_mul]
    apply Nat.mul_le_mul_right
    have ht := cost_exact m
    rw [← pow_mul, mul_comm m 2, pow_mul, show (2:ℕ)^2 = 4 by decide,pow_succ]
    have hpos : 0 < (7:ℕ)^m := by positivity
    ring_nf at ht ⊢
    omega

def bump (A : Sq (ZMod p) n) (i j : Fin n) :=
  A + vecMulVec (Pi.single j 1) (Pi.single i 1)

theorem bump_row (A : Sq (ZMod p) n) (i j : Fin n) :
    bump A i j = A.updateRow j (A j + Pi.single i 1) := by
  ext x y
  by_cases h : x = j <;> simp [bump,vecMulVec_apply,updateRow_apply,h,Pi.single_apply]

theorem bump_col (A : Sq (ZMod p) n) (i j x : Fin n) :
    (bump A i j).adjugate x j = A.adjugate x j := by
  rw [bump_row,adjugate_apply,updateRow_idem,← adjugate_apply]

theorem bump_rank (A : Sq (ZMod p) n) (i j : Fin n) (ha : A.det = 0)
    (hb : (bump A i j).det ≠ 0) : A.rank + 1 = n := by
  have hl := rank_of_det_ne_zero hb
  have hu := rank_le_card_height A
  have hn : A.rank ≠ Fintype.card (Fin n) := fun h => Pivot.full_det A h ha
  let T : Sq (ZMod p) n := vecMulVec (Pi.single j 1) (Pi.single i 1)
  have ht : T.rank ≤ 1 := rank_vecMulVec_le _ _
  have hs : (A + T).rank ≤ A.rank + T.rank := by
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  change (A + T).rank = _ at hl
  rw [Fintype.card_fin] at hu hn hl
  omega

theorem bump_outer (A : Sq (ZMod p) n) (i j : Fin n) (ha : A.det = 0)
    (hb : (bump A i j).det ≠ 0) (x y : Fin n) :
    let B := bump A i j
    B.det * B⁻¹ x j * B⁻¹ i y = A.adjugate x y := by
  have hd : (bump A i j).det = A.adjugate i j := by
    rw [bump_row,det_updateRow_add,updateRow_eq_self,ha,zero_add,← adjugate_apply]
  have hv : A.adjugate i ᵥ* A = 0 := by
    funext k
    change (A.adjugate * A) i k = _
    rw [adjugate_mul,ha,zero_smul]
    rfl
  have hr : (bump A i j).adjugate i y = A.adjugate i y := by
    have ht : (bump A i j)ᵀ = bump Aᵀ j i := by
      ext a c
      simp [bump,vecMulVec_apply,mul_comm]
    change ((bump A i j).adjugate)ᵀ y i = _
    rw [adjugate_transpose,ht,bump_col,← adjugate_transpose,transpose_apply]
  have e := Bits.adj_relation A (A.adjugate i) hv j x y
  change A.adjugate x j * A.adjugate i y = A.adjugate i j * A.adjugate x y at e
  rw [← hd,← hr,← bump_col A i j x,Bits.adjugate_eq_det_smul_inv _ hb,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at e
  apply mul_left_cancel₀ hb
  convert e using 1
  ring

def corner : (m : ℕ) → Fin (2^m)
  | 0 => 0
  | m+1 => halves m (.inr (corner m))

theorem repair_ok (m : ℕ) (W : Sq (ZMod p) (2^m)) (h : admissible m W)
    (hz : W.det = 0) :
    admissible m (bump W (corner m) (corner m)) ∧
      (bump W (corner m) (corner m)).det ≠ 0 := by
  induction m with
  | zero =>
    rw [det_fin_one] at hz
    refine ⟨trivial, ?_⟩
    rw [det_fin_one]
    simp [bump,corner,vecMulVec_apply,hz]
  | succ m ih =>
    let e := halves m
    let X := W.submatrix e e
    let A := X.toBlocks₁₁
    let B := X.toBlocks₁₂
    let C := X.toBlocks₂₁
    let D := X.toBlocks₂₂
    let S := D - C * A⁻¹ * B
    let j := corner m
    change A.det ≠ 0 ∧ admissible m A ∧ admissible m S at h
    obtain ⟨ha,hu,hv⟩ := h
    let := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha)
    have hd := det_fromBlocks₁₁ A B C D
    have hx : fromBlocks A B C D = W.submatrix e e := fromBlocks_toBlocks X
    rw [invOf_eq_nonsing_inv,hx,det_submatrix_equiv_self,hz] at hd
    obtain ⟨hr,hn⟩ := ih S hv ((mul_eq_zero.mp hd.symm).resolve_left ha)
    have he : (bump W (corner (m+1)) (corner (m+1))).submatrix e e =
        fromBlocks A B C (bump D j j) := by
      ext (x|x) (y|y) <;>
        simp [bump,corner,vecMulVec_apply,Pi.single_apply,e,A,B,C,D,X,j,
          toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂]
    have hs : bump D j j - C * A⁻¹ * B = bump S j j := by
      unfold bump S
      abel
    constructor
    · rw [admissible]
      simp only [show halves m = e from rfl,he,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,
        toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,hs]
      exact ⟨ha,hu,hr⟩
    · rw [← det_submatrix_equiv_self e,he,det_fromBlocks₁₁,invOf_eq_nonsing_inv,hs]
      exact mul_ne_zero ha hn

def repair (b p : ℕ) (W : Sq ℕ n) (j : Fin n) : Sq ℕ n :=
  of fun x y => if x = j ∧ y = j then (plus b p (W x y) 1).1 else W x y

theorem repair_words (hp : p ≤ 2^b) (W : Sq (ZMod p) n) (j : Fin n) :
    repair b p (words W) j = words (bump W j j) := by
  ext x y
  by_cases hx : x = j <;> by_cases hy : y = j <;>
    simp [repair,words,bump,vecMulVec_apply,hx,hy]
  simpa [ZMod.val_one'' (Fact.out : Nat.Prime p).ne_one] using congrArg Prod.fst (plus_spec b hp (W j j) 1)

def analyzeWith (b p m : ℕ) (W : Sq ℕ (2^m)) : ℕ × ℕ × Sq ℕ (2^m) :=
  let u := solve K b p m W
  let t := fun x y => (times b p x b y).1
  if (zeroTest b u.1).1 then
    let j := corner m
    let v := solve K b p m (repair b p W j)
    (u.1,2^m-1,of fun x y => t (t v.1 (v.2 x j)) (v.2 j y))
  else (u.1,2^m,of fun x y => t u.1 (u.2 x y))

theorem analyzeWith_ok (hk : Correct K p) (hp : p ≤ 2^b) (m : ℕ) (W : Sq (ZMod p) (2^m))
    (h : admissible m W) :
    analyzeWith K b p m (words W) = (W.det.val,W.rank,words W.adjugate) := by
  obtain ⟨hd,hi⟩ := solve_ok K hk hp m W h
  simp only [analyzeWith,hd,zeroTest_spec b (W.det.val_lt.trans_le hp),ZMod.val_eq_zero,
    decide_eq_true_eq]
  split
  next hz =>
    obtain ⟨hr,hn⟩ := repair_ok m W h hz
    obtain ⟨hv,hw⟩ := solve_ok K hk hp m _ hr
    rw [repair_words hp,hv,hw hn]
    have hk := bump_rank W _ _ hz hn
    refine Prod.ext rfl (Prod.ext (by dsimp; omega) ?_)
    ext x y
    simp only [of_apply,times_spec b hp,words,map_apply]
    exact congrArg ZMod.val (bump_outer W _ _ hz hn x y)
  next hz =>
    rw [hi hz,rank_of_det_ne_zero hz,Fintype.card_fin,Bits.adjugate_eq_det_smul_inv W hz]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext x y
    exact congrArg Prod.fst (times_spec b hp W.det (W⁻¹ x y))

def analyze (b p m : ℕ) := analyzeWith (mul b p) b p m

theorem analyze_ok (hp : p ≤ 2^b) (m : ℕ) (W : Sq (ZMod p) (2^m))
    (h : admissible m W) :
    analyze b p m (words W) = (W.det.val,W.rank,words W.adjugate) :=
  analyzeWith_ok (mul b p) (mul_ok hp) hp m W h

def analyzeCost (b m : ℕ) :=
  2*solveCost b m + b + 2*(b+1) + 2*(2^m)^2*productCost b

theorem analyzeCost_le (b m : ℕ) :
    analyzeCost b m ≤ (4*b+26)*7^m*price b := by
  have h : (2^m)^2 ≤ (7:ℕ)^m := by
    rw [← pow_mul,mul_comm m,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hp : productCost b ≤ price b := by unfold price; omega
  have hq : b + 2*(b+1) ≤ 2*7^m*price b := by
    have ht : 1 ≤ (7:ℕ)^m := by exact Nat.succ_le_of_lt (by positivity)
    exact le_trans (show b+2*(b+1) ≤ 2*1*price b by unfold price; omega)
      (by gcongr)
  unfold analyzeCost
  have hs := Nat.mul_le_mul_left 2 (solveCost_le b m)
  have hu := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) hp
  linarith

end DyadicRank.SevenWords
