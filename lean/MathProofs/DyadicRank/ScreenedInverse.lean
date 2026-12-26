import MathProofs.DyadicRank.CountView
import MathProofs.DyadicRank.MomentGrid

/-! At a screened prime, project by the inverse itself. Use the
rank-free quadrant recursion on the zero extension. A single auxiliary
prime suffices for every padded square and rectangular tile in this opening. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Matrix SevenProduct SevenWords Sparse
variable {S B q a : ℕ} {I : Type}

/-- The second branch totalizes the kernel beyond the chosen root. -/
def kernel (S B q : ℕ) : Kernel :=
  fun j => if 2^j ≤ S then MomentGrid.square S B q else PanelVote.engine S B q j

theorem covered (n B q a j : ℕ) (ha : a ≤ n)
    (hj : j ≤ Original.depth a a) :
    kernel (2^Nat.clog 2 n) B q j = MomentGrid.square (2^Nat.clog 2 n) B q (d := 2^j) := by
  rw [Original.depth,max_self] at hj
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (hj.trans (Nat.clog_mono_right 2 ha))
  unfold kernel
  exact ite_eq_left h

variable [Fact q.Prime]

theorem kernel_ok (hq : q ≤ 2^B) (hl : searchLimit (S+18) ≤ 2^B) :
    Correct (kernel S B q) q := by
  intro j A C
  unfold kernel
  split
  next h => exact MomentGrid.square_ok hq hl h A C
  next => exact PanelVote.engine_ok (n := S) hq j A C

def cropped (S B q : ℕ) (A : Sq ℕ a) :=
  let d := Original.depth a a
  let G := Quadrants.run (kernel S B q) B q d (Original.fill (2^d) A)
  G.submatrix (Original.jdx a a) (Original.idx a a)

theorem cropped_ok (hq : q ≤ 2^B) (hl : searchLimit (S+18) ≤ 2^B)
    (A : Sq (ZMod q) a) :
    cropped S B q (words A) = words (Original.back A) := by
  have e : Original.fill (2^Original.depth a a) (words A) =
      words (Original.fill (2^Original.depth a a) A) := by
    ext i j
    simp only [Original.fill,words,of_apply,map_apply]
    split_ifs <;> simp
  dsimp only [cropped]
  rw [e,Quadrants.run_ok _ (kernel_ok hq hl) hq]
  rfl

def invert (S B q : ℕ) (e : Fin a ≃ I) (M : Matrix I I ℕ) :=
  (cropped S B q (M.submatrix e e)).submatrix e.symm e.symm

theorem invert_ok [Fintype I] [DecidableEq I] (hq : q ≤ 2^B)
    (hl : searchLimit (S+18) ≤ 2^B) (e : Fin a ≃ I) (A : Matrix I I (ZMod q))
    (ha : A.det ≠ 0) :
    invert S B q e (words A) = words (A⁻¹) := by
  have h := congrArg (fun M : Sq (ZMod q) a => M.submatrix e.symm e.symm)
    (Original.back_ok (A.submatrix e e)).1
  dsimp only at h
  rw [submatrix_mul _ _ _ e.symm _ e.symm.bijective,
    submatrix_mul _ _ _ e.symm _ e.symm.bijective] at h
  simp only [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] at h
  have ht := congrArg (fun M => A⁻¹ * M) h
  simp only [← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),
    Matrix.one_mul] at ht
  have he : (words A).submatrix e e = words (A.submatrix e e) := rfl
  rw [invert,he,cropped_ok hq hl,inv_eq_left_inv ht]
  rfl

/-- The inputs and the cropped inverse are canonical residue words.
No field inversion is used in the definition. -/
def project (S B q k : ℕ) [Fact q.Prime] [Fintype I] [DecidableEq I]
    (s : Finset I) (M : Matrix I s ℤ) :=
  let C := (Bits.blockWords B k q M).1
  let G := C.submatrix (fun i : s => i.val) id
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let U := invert S B q e G
  MomentGrid.product S B s.card (fun i j => (C i j : ZMod q)) (fun i j => (U i j : ZMod q))

variable {n : ℕ} [DecidableEq I]

theorem ratio (R : I → Finset (Fin n)) (s : Finset I)
    (hg : ((gram R s).det : ZMod q) ≠ 0) (i : I) (j : s) :
    (Pivot.over (ZMod q) (Sparse.cross R s) * (Gram.reduce q (gram R s))⁻¹) i j =
      (numerator R s i j : ZMod q) / (gram R s).det := by
  let A := Gram.reduce q (gram R s)
  have hd : A.det = ((gram R s).det : ZMod q) := (Int.cast_det _).symm
  have hn : A.det ≠ 0 := by rw [hd]; exact hg
  rw [← Bits.reduce_numerator q R s i j,Bits.adjugate_eq_det_smul_inv A hn,← hd]
  apply (eq_div_iff hn).mpr
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem project_ok [Fintype I] (hq : q ≤ 2^B) (hl : searchLimit (S+18) ≤ 2^B)
    (R : I → Finset (Fin n)) (s : Finset I) (hs : s.card ≤ S)
    (hg : ((gram R s).det : ZMod q) ≠ 0) (i : I) (j : s) :
    project S B q (bits (limit (Fin n))) s (Sparse.cross R s) i j =
      (numerator R s i j : ZMod q) / (gram R s).det := by
  let k := bits (limit (Fin n))
  let C := Pivot.over (ZMod q) (Sparse.cross R s)
  let A := Gram.reduce q (gram R s)
  have hc : (Bits.blockWords B k q (Sparse.cross R s)).1 = words C := by
    ext x y
    exact congrArg Prod.fst
      (Bits.reduce_spec B hq k (Sparse.cross R s x y) (Bits.cross_lt R s x y))
  have he : (words C).submatrix (fun x : s => x.val) id = words A := rfl
  have hd : A.det = ((gram R s).det : ZMod q) := (Int.cast_det _).symm
  have hn : A.det ≠ 0 := by rw [hd]; exact hg
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨j.val,j.property⟩
  dsimp only [project]
  rw [hc,he,invert_ok hq hl _ A hn,MomentGrid.product_ok hq hl hp hs]
  simp only [words,Matrix.map_apply,ZMod.natCast_zmod_val]
  exact ratio R s hg i j

end DyadicRank.Cache.Slots.Deferred.Direct
