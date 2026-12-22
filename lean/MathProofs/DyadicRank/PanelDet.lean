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

end DyadicRank.PanelDet
