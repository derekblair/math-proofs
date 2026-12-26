import MathProofs.DyadicRank.CountPivots

/-! Row pivoting on the entire left panel before each Schur split. -/
namespace DyadicRank.PanelDet
open Matrix SevenProduct SevenWords Original
variable {p b m : ℕ} [Fact p.Prime]

def left (m : ℕ) (i : Fin (2^m)) := halves m (.inl i)

def shuffle (s : Finset (Fin (2^(m+1)))) (h : s.card = 2^m) :
    Equiv.Perm (Fin (2^(m+1))) :=
  let hc : sᶜ.card = 2^m := by rw [Finset.card_compl,Fintype.card_fin,h,pow_succ]; omega
  let r := (sᶜ.orderIsoOfFin hc).toEquiv.trans
    (Equiv.subtypeEquivRight (p := fun i => i ∈ sᶜ) (q := fun i => i ∉ s)
      (fun _ => Finset.mem_compl))
  (halves m).symm.trans (((s.orderIsoOfFin h).toEquiv.sumCongr r).trans
    (Equiv.sumCompl (fun i => i ∈ s)))

theorem first (s : Finset (Fin (2^(m+1)))) (h : s.card = 2^m) (i : Fin (2^m)) :
    shuffle s h (left m i) = (s.orderIsoOfFin h i).val := by
  simp only [shuffle,left,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

def panelRows (T : Kernel) (b p m : ℕ) (W : Sq ℕ (2^(m+1))) :=
  (Original.discover T b p (W.submatrix id (left m))).rows

theorem full (T : Kernel) (ht : Correct T p) (hp : p ≤ 2^b)
    (W : Sq (ZMod p) (2^(m+1))) (hw : W.det ≠ 0) :
    (panelRows T b p m (words W)).card = 2^m := by
  have he := congrArg (fun X => X.submatrix (left m) (left m))
    (nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hw))
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_one (left m)
    ((halves m).injective.comp Sum.inl_injective)] at he
  have hr := rank_mul_le_right (W⁻¹.submatrix (left m) id) (W.submatrix id (left m))
  rw [he,rank_one,Fintype.card_fin] at hr
  exact (discover_ok T ht hp (W.submatrix id (left m))).1.trans
    (le_antisymm ((rank_le_card_width _).trans (Fintype.card_fin _).le) hr)

theorem pivot (T : Kernel) (ht : Correct T p) (hp : p ≤ 2^b)
    (W : Sq (ZMod p) (2^(m+1))) (h : (panelRows T b p m (words W)).card = 2^m) :
    ((W.submatrix (shuffle _ h) id).submatrix (halves m) (halves m)).toBlocks₁₁.det ≠ 0 := by
  let A := W.submatrix id (left m)
  let z := Original.discover T b p (words A)
  let B := ((W.submatrix (shuffle _ h) id).submatrix (halves m) (halves m)).toBlocks₁₁
  let e := z.rows.orderIsoOfFin h
  have hx : B.submatrix e.symm (fun j : z.cols => j.val) =
      A.submatrix (fun i : z.rows => i.val) (fun j : z.cols => j.val) := by
    ext i j
    change W (shuffle _ h (left m (e.symm i))) _ = W i.val _
    rw [first]
    change W (e (e.symm i)).val _ = _
    rw [e.apply_symm_apply]
    rfl
  have hr := rank_submatrix_le B e.symm (fun j : z.cols => j.val)
  obtain ⟨hs,_,hm,_⟩ := discover_ok T ht hp A
  rw [hx,hm,← hs] at hr
  exact Pivot.full_det B (le_antisymm (rank_le_card_height _) (by rw [Fintype.card_fin]; exact h.ge.trans hr))

def signed (b p : ℕ) (u : ℤˣ) (x : ℕ) :=
  if u = 1 then x else (Bits.times b p (p-1) b x).1

theorem signed_ok (hp : p ≤ 2^b) (u : ℤˣ) (x : ZMod p) :
    signed b p u ((u.val : ZMod p)*x).val = x.val := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simp [signed]
  · simp [signed,← Bits.neg_one_word (p := p),Bits.times_spec b hp]

def compute (T : Kernel) (b p : ℕ) : (m : ℕ) → Sq ℕ (2^m) → ℕ
  | 0,W => W 0 0
  | m+1,W =>
    let s := panelRows T b p m W
    if h : s.card = 2^m then
      let σ := shuffle s h
      let X := (W.submatrix σ id).submatrix (halves m) (halves m)
      let E := Quadrants.run T b p m X.toBlocks₁₁
      let S := complement T b p m E X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
      signed b p (Equiv.Perm.sign σ)
        (Bits.times b p (compute T b p m X.toBlocks₁₁) b (compute T b p m S)).1
    else 0

theorem compute_ok (T : Kernel) (ht : Correct T p) (hp : p ≤ 2^b)
    (m : ℕ) (W : Sq (ZMod p) (2^m)) : compute T b p m (words W) = W.det.val := by
  induction m with
  | zero => rw [compute,det_fin_one]; rfl
  | succ m ih =>
    rw [compute]
    dsimp only
    split
    next h =>
      let σ := shuffle _ h
      let X := (W.submatrix σ id).submatrix (halves m) (halves m)
      let A := X.toBlocks₁₁
      let B := X.toBlocks₁₂
      let C := X.toBlocks₂₁
      let D := X.toBlocks₂₂
      have ha : A.det ≠ 0 := pivot T ht hp W h
      have hu := isUnit_iff_ne_zero.mpr ha
      let := invertibleOfIsUnitDet A hu
      have hd := det_fromBlocks₁₁ A B C D
      have hx : fromBlocks A B C D = (W.submatrix σ id).submatrix (halves m) (halves m) :=
        fromBlocks_toBlocks X
      rw [invOf_eq_nonsing_inv,hx,det_submatrix_equiv_self,det_permute] at hd
      have e := congrArg (fun Y => A⁻¹ * Y) (Quadrants.solve_ok m A)
      simp only [← Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.one_mul] at e
      have hi : Quadrants.solve m A = A⁻¹ := (inv_eq_left_inv e).symm
      change signed b p (Equiv.Perm.sign σ)
        (Bits.times b p (compute T b p m (words A)) b (compute T b p m
          (complement T b p m (Quadrants.run T b p m (words A))
            (words B) (words C) (words D)))).1 = _
      rw [Quadrants.run_ok T ht hp,hi,complement_ok T ht hp,ih,ih,Bits.times_spec b hp]
      dsimp only
      rw [← hd,signed_ok hp]
    next h =>
      have hz : W.det = 0 := by
        by_contra hn
        exact h (full T ht hp W hn)
      simp [hz]

variable {n : ℕ}

abbrev side (n : ℕ) := 2^Nat.clog 2 n

def extend {R : Type} [Zero R] [One R] (A : Sq R n) : Sq R (side n) :=
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le
    (show n ≤ side n from Nat.le_pow_clog (by decide) n)))
  (fromBlocks A 0 0 (1 : Sq R (side n - n))).submatrix e.symm e.symm

theorem extend_det (A : Sq (ZMod p) n) : (extend A).det = A.det := by
  rw [extend,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,det_one,mul_one]

theorem extend_words (A : Sq (ZMod p) n) : extend (words A) = words (extend A) := by
  have h : (fromBlocks (words A) 0 0 (1 : Sq ℕ (side n - n))) =
      words (fromBlocks A 0 0 (1 : Sq (ZMod p) (side n - n))) := by
    ext (i|i) (j|j) <;> simp [words,Matrix.one_apply,apply_ite ZMod.val,ZMod.val_one'' (Fact.out : p.Prime).ne_one]
  unfold extend
  rw [h]
  rfl

def detW (T : Kernel) (b p : ℕ) (W : Sq ℕ n) :=
  compute T b p (Nat.clog 2 n) (extend W)

theorem detW_ok (T : Kernel) (ht : Correct T p) (hp : p ≤ 2^b) (A : Sq (ZMod p) n) :
    detW T b p (words A) = A.det.val := by
  rw [detW,extend_words,compute_ok T ht hp,extend_det]

def analyze (T : Kernel) (b p : ℕ) (W : Sq ℕ n) :=
  let d := detW T b p W
  let r := counted T b p W
  if (Bits.zeroTest b d).1 then
    let U := SevenWords.sub b p 1 (productW T r.1 W)
    let V := SevenWords.sub b p 1 (productW T W r.1)
    (d,r.2.1,Quadrants.outer b p W U V (detW T b p))
  else (d,r.2.1,of fun i j => (Bits.times b p d b (r.1 i j)).1)

theorem analyze_ok (T : Kernel) (ht : Correct T p) (hp : p ≤ 2^b) (A : Sq (ZMod p) n) :
    analyze T b p (words A) = (A.det.val,A.rank,words A.adjugate) := by
  simp only [analyze,detW_ok T ht hp,counted_ok T ht hp,
    Bits.zeroTest_spec b (A.det.val_lt.trans_le hp),ZMod.val_eq_zero,decide_eq_true_eq]
  split
  next h =>
    have ho : (1 : Sq ℕ n) = words (1 : Sq (ZMod p) n) := by
      ext i j
      simp [words,Matrix.one_apply,apply_ite ZMod.val,ZMod.val_one'' (Fact.out : p.Prime).ne_one]
    rw [productW_ok _ ht,productW_ok _ ht,ho,sub_ok hp,sub_ok hp,
      Quadrants.outer_ok hp A _ h (back_ok A).1 _ (detW_ok T ht hp)]
  next h =>
    have e := congrArg (fun X => A⁻¹ * X) (back_ok A).1
    simp only [← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mul] at e
    rw [show back A = A⁻¹ from (inv_eq_left_inv e).symm,Bits.adjugate_eq_det_smul_inv A h]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext i j
    exact congrArg Prod.fst (Bits.times_spec b hp A.det (A⁻¹ i j))

theorem odd_ok (hp : p ≤ 2^b) (hn : (16 : ZMod p) ≠ 0) (A : Sq (ZMod p) n) :
    analyze (Rank48.kernel b p (Rank48.generate b p)) b p (words A) =
      (A.det.val,A.rank,words A.adjugate) := by
  rw [Rank48.generate_eq hp hn]
  exact analyze_ok _ (fun _ => Rank48.square_ok hp hn) hp A

open Rank48 Quadrants

/-- Static modular charge. The panel uses a full parent inverse. Allow one
parent layer for support tests and the sign correction, and one child
layer for the complement and the determinant product. -/
def detCost (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 2*detCost b m + work b (m+1) + layer b (m+1) + work b m + layer b m

theorem layer_mono (b m : ℕ) : layer b m ≤ layer b (m+1) := by
  have hm : Monotone (budget b) := by
    apply monotone_nat_of_le_succ
    intro k
    conv_rhs => rw [budget]
    omega
  unfold layer
  have h : (2:ℕ)^m ≤ 2^(m+1) := by rw [pow_succ]; omega
  have hl := hm (Nat.clog_mono_right 4 h)
  gcongr

theorem cost_le (b m : ℕ) : detCost b m ≤ 4*work b m := by
  induction m with
  | zero => simp [detCost]
  | succ m ih =>
    rw [detCost]
    have e : work b (m+1) = _ := work.eq_2 b m
    rw [e]
    have := layer_mono b m
    omega

/-- Two determinants, the reflexive inverse, two layers for the projectors,
tests and outer product, and two scalar inversions. Excludes index work
and the natural counter. -/
def allCost (b m : ℕ) :=
  2*detCost b m + work b m + 2*layer b m + 4*b*price b

theorem allCost_le (b m : ℕ) :
    allCost b m ≤ (76*b+1332000)*48^(m/2)*price b := by
  have h : 4*b*price b ≤ 4*b*48^(m/2)*price b := by
    apply Nat.mul_le_mul_right
    exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold allCost
  linarith only [h,cost_le b m,total_work b m,Nat.zero_le (layer b m)]

end DyadicRank.PanelDet
