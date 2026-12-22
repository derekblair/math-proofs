import MathProofs.DyadicRank.Original

/-! Rank from support bits, without natural-number sums in the recursion. -/
namespace DyadicRank.Original
open SevenProduct SevenWords Matrix Quadrants
variable {a c n p b : ℕ} [Fact p.Prime]

def tally (w : ℕ) (s : Finset (Fin a)) : List (Fin a) → ℕ × ℕ
  | [] => (0,0)
  | i :: is =>
    let t := tally w s is
    let r := Bits.adc w t.1 0 (if i ∈ s then 1 else 0)
    (r.1,r.2+t.2)

theorem tally_ok (w : ℕ) (s : Finset (Fin a)) (l : List (Fin a)) (h : l.length < 2^w) :
    tally w s l = ((l.filter fun i => decide (i ∈ s)).length,l.length*w) := by
  induction l with
  | nil => simp [tally]
  | cons i l ih =>
    rw [List.length_cons] at h
    rw [tally,ih (by omega)]
    have t : (l.filter fun j => decide (j ∈ s)).length < 2^w :=
      (List.length_filter_le _ _).trans_lt (by omega)
    simp only [Bits.adc_spec w _ 0 (if i ∈ s then 1 else 0) t (by omega) (by split <;> decide)]
    by_cases hi : i ∈ s <;> simp [hi,Nat.succ_mul,add_comm]

def counted (T : Kernel) (b p : ℕ) (A : Matrix (Fin a) (Fin c) ℕ) :=
  let G := (Quadrants.run T b p (depth a c) (fill _ A)).submatrix (jdx a c) (idx a c)
  let z := scan b G
  let t := tally (Nat.clog 2 (a+1)) z.rows (List.finRange a)
  (G,t.1,z.tests+t.2)

theorem counted_ok (T : Kernel) (ht : Correct T p) (hp : p ≤ 2^b)
    (A : Matrix (Fin a) (Fin c) (ZMod p)) :
    counted T b p (words A) = (words (back A), A.rank, 2*a*c*b+a*Nat.clog 2 (a+1)) := by
  have h := discover_ok T ht hp A
  rw [discover,rectangle_ok T ht hp] at h
  have e : fill (2^depth a c) (words A) = words (fill (2^depth a c) A) := by
    ext i j
    simp only [fill,words,of_apply,map_apply]
    split_ifs <;> simp
  rw [counted,e,Quadrants.run_ok T ht hp]
  let z := scan b (words (back A))
  change (_, (tally _ z.rows _).1, z.tests + (tally _ z.rows _).2) = _
  have t := tally_ok (Nat.clog 2 (a+1)) z.rows (List.finRange a)
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) (a+1))
  have l : ((List.finRange a).filter fun i => decide (i ∈ z.rows)).length = z.rows.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange a).filter _)]
    congr 1
    ext i
    simp
  rw [t,l,List.length_finRange,show z.rows.card = A.rank from h.1,
    show z.tests = 2*a*c*b from h.2.2.2]
  rfl

def search (b : ℕ) (A : Sq ℕ n) :=
  Bits.pivotScan b ((List.finRange n) ×ˢ (List.finRange n)) (fun t => A t.1 t.2)

theorem search_ok (hp : p ≤ 2^b) (A : Sq (ZMod p) n) :
    (search b (words A)).1 = locate (words A) ∧ (search b (words A)).2 ≤ b*n*n := by
  constructor
  · exact Bits.pivotScan_value _ _ _ (fun i _ => (A i.1 i.2).val_lt.trans_le hp)
  · unfold search
    apply (Bits.pivotScan_cost_le _ _ _).trans
    simp [List.length_product,mul_assoc]

def productW (T : Kernel) (A B : Sq ℕ n) :=
  let m := Nat.clog 2 n
  let i := Fin.castLE (Nat.le_pow_clog (show 1 < 2 by decide) n)
  (T m (padded _ A) (padded _ B)).submatrix i i

theorem productW_ok (T : Kernel) (ht : Correct T p) (A B : Sq (ZMod p) n) :
    productW T (words A) (words B) = words (A*B) := by
  simp only [productW,padded_ok,ht]
  exact congrArg words (crop_mul (Nat.le_pow_clog (by decide) n) A B)

def binaryT (n : ℕ) := liftKernel (2^depth n n)

def determinant (A : Sq ℕ n) :=
  if (counted (binaryT n) 1 2 A).2.1 = n then 1 else 0

theorem determinant_ok (A : Sq (ZMod 2) n) : determinant (words A) = A.det.val := by
  rw [determinant,counted_ok (binaryT n) (lift_correct _) (by decide : 2 ≤ 2^1)]
  dsimp only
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

def binaryAll (A : Sq ℕ n) :=
  let T := binaryT n
  let r := counted T 1 2 A
  if r.2.1 = n then (1,r.2.1,r.1)
  else
    let U := SevenWords.sub 1 2 1 (productW T r.1 A)
    let V := SevenWords.sub 1 2 1 (productW T A r.1)
    (0,r.2.1,outer 1 2 A U V determinant)

theorem binaryAll_ok (A : Sq (ZMod 2) n) :
    binaryAll (words A) = (A.det.val,A.rank,words A.adjugate) := by
  have ht : Correct (binaryT n) 2 := lift_correct _
  have hd := determinant_ok A
  simp only [determinant,counted_ok _ ht (by decide : 2 ≤ 2^1)] at hd
  simp only [binaryAll,counted_ok _ ht (by decide : 2 ≤ 2^1)]
  split
  next h =>
    have hn := Pivot.full_det A (by simpa using h)
    have he : A.det = 1 := ZMod.val_injective 2 (by simpa [h,ZMod.val_one'' (by decide : 2 ≠ 1)] using hd.symm)
    have e := congrArg (fun X => A⁻¹ * X) (back_ok A).1
    simp only [← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.one_mul] at e
    rw [show back A = A⁻¹ from (inv_eq_left_inv e).symm,Bits.adjugate_eq_det_smul_inv A hn,he,one_smul]
    rfl
  next h =>
    have he : A.det = 0 := by simpa [h] using hd.symm
    have ho : (1 : Sq ℕ n) = words (1 : Sq (ZMod 2) n) := by
      ext i j
      simp [words,Matrix.one_apply,apply_ite ZMod.val,ZMod.val_one'' (by decide : 2 ≠ 1)]
    rw [productW_ok _ ht,productW_ok _ ht,ho,sub_ok (by decide : 2 ≤ 2^1),
      sub_ok (by decide : 2 ≤ 2^1),outer_ok (by decide) A _ he (back_ok A).1 _ determinant_ok,he]
    rfl

end DyadicRank.Original
