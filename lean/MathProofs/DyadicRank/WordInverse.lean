import MathProofs.DyadicRank.WordBasis
import Mathlib.FieldTheory.Finite.Basic

/-! An implemented determinant on residue words. The determinant of a square
matrix over a prime field is computed by elimination and expansion along the
first column: a nonzero pivot is found in the first column, the other rows are
cleared below and above it, and the determinant is the signed pivot times the
determinant of the minor. On words of `b` bits the pivot search is a budget of
`b` columns per row, the reciprocal of the pivot and its negation cost
`(2b+1)·productCost`, each cleared entry is one `cell`, and the two final
products cost `productCost` each. The value is the determinant and the cost is
at most `d²(b + (2b+3)·productCost + d·cellCost)` at dimension `d`. -/

noncomputable section
namespace DyadicRank.Bits
open Matrix Finset

variable {p : ℕ} [hp : Fact p.Prime]

set_option linter.unusedSectionVars false in
theorem words_apply (A : Matrix I J (ZMod p)) (x : I) (y : J) : words A x y = (A x y).val := rfl

/-- The sign `(-1)^i` as a word. -/
def signWord (p i : ℕ) : ℕ := if i % 2 = 0 then 1 else p - 1

theorem signWord_val (i : ℕ) : (signWord p i : ℕ) = ((-1 : ZMod p) ^ i).val := by
  have hs : ∀ k : ℕ, (-1 : ZMod p) ^ (2 * k + 1) = -1 := by
    intro k
    have h2 : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
      rw [← pow_add, show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
    rw [show 2 * k + 1 = k + k + 1 by omega, pow_add, pow_add, pow_one, h2, one_mul]
  unfold signWord
  split
  · next h =>
    rw [show i = 2 * (i / 2) by omega, pow_mul, neg_one_sq, one_pow]
    exact (ZMod.val_one'' hp.out.ne_one).symm
  · next h =>
    rw [show i = 2 * (i / 2) + 1 by omega, hs, neg_one_word (p := p)]

private theorem adc_cost (b x y c : ℕ) : (adc b x y c).2 = b := by
  induction b generalizing x y c with
  | zero => rfl
  | succ b ih =>
    simp only [adc, ih]

/-- The columns of a modular sum do not depend on the operands. -/
theorem plus_cost (b p x y : ℕ) : (plus b p x y).2 = 2 * (b+1) := by
  simp only [plus, adc_cost]
  omega

/-- The columns of a modular product do not depend on the operands. -/
theorem times_cost (b p x : ℕ) : ∀ (k y : ℕ), (times b p x k y).2 = 4 * (b+1) * k := by
  intro k
  induction k with
  | zero => intro y; rfl
  | succ k ih =>
    intro y
    simp only [times, plus_cost, ih]
    ring

/-- The columns of an elimination cell do not depend on the operands. -/
theorem cell_cost (b p a c r q : ℕ) : (cell b p a c r q).2 = cellCost b := by
  simp [cell, times_cost, plus_cost, cellCost, productCost]
  ring

/-- The negated reciprocal of a nonzero word, with its columns. -/
def negRecip (b p : ℕ) (x : ℕ) : ℕ × ℕ :=
  let t := reciprocal b p x
  let q := times b p t.1 b (p-1)
  (q.1, t.2 + q.2)

theorem negRecip_spec (b : ℕ) (h : p ≤ 2^b) (x : ZMod p) (hx : x ≠ 0) :
    negRecip b p x.val = (ZMod.val (x⁻¹ * (-1) : ZMod p), (2*b+1) * productCost b) := by
  have hr := reciprocal_spec b h x hx
  have ht := times_spec b h x⁻¹ (-1)
  rw [neg_one_word (p := p)] at ht
  show ((times b p (reciprocal b p x.val).1 b (p-1)).1,
      (reciprocal b p x.val).2 + (times b p (reciprocal b p x.val).1 b (p-1)).2) = _
  rw [hr, ht, Prod.ext_iff]
  exact ⟨rfl, by unfold productCost; ring⟩

/-- The minor of the cleared matrix on words: the rows other than the pivot row,
the columns other than the first, cleared against the pivot row. -/
def clearedWords (b p : ℕ) (d : ℕ) (W : Matrix (Fin (d+1)) (Fin (d+1)) ℕ) (i : Fin (d+1)) (q : ℕ) :
    Matrix (Fin d) (Fin d) ℕ :=
  Matrix.of fun a c =>
    (cell b p (W (i.succAbove a) (Fin.succ c)) (W (i.succAbove a) 0) (W i (Fin.succ c)) q).1

theorem clearedWords_cost (b p : ℕ) (d : ℕ) (W : Matrix (Fin (d+1)) (Fin (d+1)) ℕ)
    (i : Fin (d+1)) (q : ℕ) :
    ∑ a : Fin d, ∑ c : Fin d,
        (cell b p (W (i.succAbove a) (Fin.succ c)) (W (i.succAbove a) 0) (W i (Fin.succ c)) q).2 =
      d * d * cellCost b := by
  simp only [cell_cost, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]
  ring

/-- One step of the determinant at a found pivot: the determinant of the
minor, the pivot and the sign, at the cost of the pivot search, the negated
reciprocal, the cleared minor, the recursion and the two products. -/
def detStep (b p : ℕ) (d : ℕ) (W : Matrix (Fin (d+1)) (Fin (d+1)) ℕ) (i : Fin (d+1))
    (q r : ℕ × ℕ) : ℕ × ℕ :=
  let u := times b p (W i 0) b r.1
  let v := times b p (signWord p i.val) b u.1
  (v.1, b * (d+1) + q.2 + d * d * cellCost b + r.2 + u.2 + v.2)

/-- The determinant of a matrix on words of `b` bits by elimination and
expansion along the first column, with its full-adder columns. -/
def detW (b p : ℕ) : (d : ℕ) → Matrix (Fin d) (Fin d) ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | d+1, W =>
    match univ.toList.find? (fun i : Fin (d+1) => decide (W i 0 ≠ 0)) with
    | none => (0, b * (d+1))
    | some i =>
      detStep b p d W i (negRecip b p (W i 0))
        (detW b p d (clearedWords b p d W i (negRecip b p (W i 0)).1))

/-- The columns of one level of the determinant at dimension `k`: `b` columns
per pivot test, `(2b+3)` products and one cell per cleared entry. -/
def detLevel (b k : ℕ) : ℕ := b * k + (2*b+3) * productCost b + (k-1) * (k-1) * cellCost b

/-- The columns of the determinant at dimension `d`: the sum of its levels. -/
def detCost (b d : ℕ) : ℕ := ∑ k ∈ Finset.Ico 1 (d+1), detLevel b k

theorem detCost_succ (b d : ℕ) : detCost b (d+1) = detCost b d + detLevel b (d+1) := by
  unfold detCost
  rw [Finset.sum_Ico_succ_top (by omega)]

/-- The cost of one level fits the cost of the dimension. -/
private theorem detCost_step (b d x : ℕ) (hx : x ≤ detCost b d) :
    b * (d+1) + (2*b+1) * productCost b + d * d * cellCost b + x + 4 * (b+1) * b +
      4 * (b+1) * b ≤ detCost b (d+1) := by
  rw [detCost_succ]
  have hr : b * (d+1) + (2*b+1) * productCost b + d * d * cellCost b + x + 4 * (b+1) * b +
      4 * (b+1) * b = x + (b * (d+1) + (2*b+3) * productCost b + d * d * cellCost b) := by
    unfold productCost
    ring
  rw [hr]
  refine (Nat.add_le_add_right hx _).trans_eq ?_
  unfold detLevel
  rw [Nat.add_sub_cancel]

section
variable {n : ℕ} {K : Type} [Field K]

/-- The pivot row stays, and every other row loses its first entry against
the pivot row. -/
def cleared (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of fun k y => if k = i then A k y else A k y - A k 0 * (A i y / A i 0)

theorem cleared_apply (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) (k y : Fin (n+1)) :
    cleared A i k y = if k = i then A k y else A k y - A k 0 * (A i y / A i 0) := rfl

/-- One row cleared against the pivot row. -/
private def clearRow (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i k : Fin (n+1))
    (M : Matrix (Fin (n+1)) (Fin (n+1)) K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  M.updateRow k (M k - (A k 0 / A i 0) • M i)

/-- The rows other than the pivot row. -/
private def others (i : Fin (n+1)) : List (Fin (n+1)) :=
  (univ.toList : List (Fin (n+1))).filter (fun k => decide (k ≠ i))

private theorem others_mem (i k : Fin (n+1)) : k ∈ others i ↔ k ≠ i := by
  simp [others]

private theorem entry_fold (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) :
    ∀ (l : List (Fin (n+1))), l.Nodup → (∀ k ∈ l, k ≠ i) →
    ∀ (M : Matrix (Fin (n+1)) (Fin (n+1)) K) k y,
      (l.foldl (fun M k => clearRow A i k M) M) k y =
        if k ∈ l then M k y - (A k 0 / A i 0) * M i y else M k y := by
  intro l
  induction l with
  | nil => intro _ _ M k y; simp
  | cons k₀ l ih =>
    intro hnd hni M k y
    obtain ⟨hk₀, htl⟩ := List.nodup_cons.mp hnd
    have hk₀i : k₀ ≠ i := hni k₀ List.mem_cons_self
    rw [List.foldl_cons, ih htl (fun z hz => hni z (List.mem_cons_of_mem _ hz)) _ k y]
    have hrow : ∀ y, (clearRow A i k₀ M) i y = M i y := fun y => by
      simp [clearRow, Matrix.updateRow_ne (Ne.symm hk₀i)]
    by_cases hk : k = k₀
    · subst hk
      have e : clearRow A i k M k y = M k y - (A k 0 / A i 0) * M i y := by
        simp [clearRow]
      rw [ite_eq_right hk₀, e, ite_eq_left (by simp)]
    · have e : clearRow A i k₀ M k y = M k y := by simp [clearRow, Matrix.updateRow_ne hk]
      rw [e, hrow]
      by_cases h : k ∈ l
      · rw [ite_eq_left h, ite_eq_left (by simp [h])]
      · rw [ite_eq_right h, ite_eq_right (by simp [h, hk])]

private theorem det_fold (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) :
    ∀ (l : List (Fin (n+1))) (M : Matrix (Fin (n+1)) (Fin (n+1)) K),
    (∀ k ∈ l, k ≠ i) → ((l.foldl (fun M k => clearRow A i k M) M).det = M.det) := by
  intro l
  induction l with
  | nil => intro M _; simp
  | cons k l ih =>
    intro M hm
    have hk : k ≠ i := hm k List.mem_cons_self
    have hrow : M k - (A k 0 / A i 0) • M i = M k + -(A k 0 / A i 0) • M i := by
      funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hstep : (clearRow A i k M).det = M.det := by
      unfold clearRow
      rw [hrow]
      exact Matrix.det_updateRow_add_smul_self M hk (-(A k 0 / A i 0))
    rw [List.foldl_cons, ih _ (fun z hz => hm z (List.mem_cons_of_mem _ hz)), hstep]

theorem cleared_det (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) :
    (cleared A i).det = A.det := by
  have hnd : (others i).Nodup := (nodup_toList _).filter _
  have hfold := det_fold A i (others i) A (fun k hk => (others_mem i k).mp hk)
  have heq : cleared A i = (others i).foldl (fun M k => clearRow A i k M) A := by
    refine Matrix.ext fun k y => ?_
    rw [entry_fold A i _ hnd (fun k hk => (others_mem i k).mp hk) A k y]
    by_cases h : k = i
    · subst h
      rw [ite_eq_right (by simp [others_mem]), cleared_apply]
      simp
    · rw [ite_eq_left ((others_mem i k).mpr h), cleared_apply, ite_eq_right h]
      rw [div_mul_eq_mul_div, mul_div_assoc']
  rw [heq]
  exact hfold

/-- Expansion along the first column once it holds the pivot alone. -/
theorem det_eq_cleared (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) (h : A i 0 ≠ 0) :
    A.det = (-1) ^ (i : ℕ) * A i 0 * ((cleared A i).submatrix i.succAbove Fin.succ).det := by
  rw [← cleared_det A i, Matrix.det_succ_column_zero]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro k _ hk
    have e : (cleared A i) k 0 = 0 := by
      rw [cleared_apply]
      simp [hk, div_self h]
    rw [e]
    ring
  · intro hmem
    exact absurd (mem_univ i) hmem
  · have e : (cleared A i) i 0 = A i 0 := by
      rw [cleared_apply, ite_eq_left rfl]
    rw [e]

end

theorem clearedWords_spec (b : ℕ) (h : p ≤ 2^b) (A : Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p))
    (i : Fin (d+1)) (hne : A i 0 ≠ 0) :
    clearedWords b p d (words A) i (negRecip b p ((words A) i 0)).1 =
      words ((cleared A i).submatrix i.succAbove Fin.succ) := by
  have hq : (negRecip b p (A i 0).val).1 = ZMod.val ((A i 0)⁻¹ * (-1) : ZMod p) :=
    congrArg Prod.fst (negRecip_spec b h _ hne)
  ext a c
  simp only [clearedWords, Matrix.of_apply, words_apply, Matrix.submatrix_apply]
  rw [cleared_apply]
  have hs : i.succAbove a ≠ i := Fin.succAbove_ne i a
  rw [ite_eq_right hs, hq]
  simp only [cell_spec b h]
  rw [div_eq_mul_inv]
  ring

/-- The words of the determinant: the value is the determinant and the cost
stays within `detCost`. -/
theorem detW_spec (b : ℕ) (h : p ≤ 2^b) : (d : ℕ) → (A : Matrix (Fin d) (Fin d) (ZMod p)) →
    (detW b p d (words A)).1 = A.det.val ∧ (detW b p d (words A)).2 ≤ detCost b d := by
  intro d
  induction d with
  | zero =>
    intro A
    have h1 : A.det = 1 := Matrix.det_fin_zero
    refine ⟨?_, Nat.zero_le _⟩
    show (1 : ℕ) = A.det.val
    rw [h1, ZMod.val_one'' hp.out.ne_one]
  | succ d ih =>
    intro A
    have hz : (fun i : Fin (d+1) => decide ((words A) i 0 ≠ 0)) =
        fun i => decide (A i 0 ≠ 0) := by
      funext i
      simp [words_apply, ZMod.val_eq_zero]
    rw [detW, hz]
    cases hf : univ.toList.find? (fun i : Fin (d+1) => decide (A i 0 ≠ 0)) with
    | none =>
      have hall : ∀ i : Fin (d+1), A i 0 = 0 := by
        intro i
        have hnone := (List.find?_eq_none.mp hf) i (by simp)
        simp only [Bool.not_eq_true] at hnone
        exact of_not_not (of_decide_eq_false hnone)
      have hd : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hall
      simp only [hd, ZMod.val_zero]
      refine ⟨trivial, ?_⟩
      rw [detCost_succ]
      have h1 : b * (d+1) ≤ detLevel b (d+1) := by
        unfold detLevel
        omega
      exact h1.trans (Nat.le_add_left _ _)
    | some i =>
      have hne : A i 0 ≠ 0 := by
        have := List.find?_some hf
        exact of_decide_eq_true this
      obtain ⟨hv, hc⟩ := ih ((cleared A i).submatrix i.succAbove Fin.succ)
      rw [← clearedWords_spec b h A i hne, words_apply] at hv hc
      have hu : (times b p (A i 0).val b
          (detW b p d (clearedWords b p d (words A) i (negRecip b p (A i 0).val).1)).1).1 =
          ZMod.val (A i 0 * ((cleared A i).submatrix i.succAbove Fin.succ).det : ZMod p) := by
        rw [hv]
        exact congrArg Prod.fst (times_spec b h _ _)
      have hv2 := det_eq_cleared A i hne
      have hsign : signWord p i.val = ZMod.val ((-1 : ZMod p) ^ (i : ℕ)) := signWord_val i.val
      have hfinal : (detStep b p d (words A) i (negRecip b p ((words A) i 0))
          (detW b p d (clearedWords b p d (words A) i (negRecip b p ((words A) i 0)).1))).1 =
          A.det.val := by
        simp only [detStep]
        rw [words_apply, hu, hsign, times_spec b h _ _, hv2]
        ring
      have hcost : (detStep b p d (words A) i (negRecip b p ((words A) i 0))
          (detW b p d (clearedWords b p d (words A) i (negRecip b p ((words A) i 0)).1))).2 ≤
          detCost b (d+1) := by
        simp only [detStep]
        rw [words_apply]
        have ht1 := times_spec b h (A i 0) ((cleared A i).submatrix i.succAbove Fin.succ).det
        have ht2 := times_spec b h ((-1 : ZMod p) ^ (i : ℕ))
          (A i 0 * ((cleared A i).submatrix i.succAbove Fin.succ).det)
        change b * (d+1) + (negRecip b p (A i 0).val).2 + d * d * cellCost b +
          (detW b p d (clearedWords b p d (words A) i (negRecip b p (A i 0).val).1)).2 +
          (times b p (A i 0).val b
            (detW b p d (clearedWords b p d (words A) i (negRecip b p (A i 0).val).1)).1).2 +
          (times b p (signWord p i.val) b
            (times b p (A i 0).val b
              (detW b p d (clearedWords b p d (words A) i (negRecip b p (A i 0).val).1)).1).1).2 ≤
          detCost b (d+1)
        rw [congrArg Prod.snd (negRecip_spec b h (A i 0) hne)]
        simp only [times_cost]
        exact detCost_step b d _ hc
      exact ⟨hfinal, hcost⟩


/-- One level at dimension `k+1` stays within the growth of the cube `k^3`
times `b + (2b+3)·productCost + cellCost`. -/
private theorem detLevel_le (b k : ℕ) :
    ((detLevel b (k+1) : ℕ) : ℤ) ≤ (((k+1)^3 - k^3 : ℕ) : ℤ) *
      ((b + (2*b+3) * productCost b + cellCost b : ℕ) : ℤ) := by
  have hk : 0 ≤ (k:ℤ) := Nat.cast_nonneg _
  have hP : 0 ≤ (productCost b : ℤ) := Nat.cast_nonneg _
  have hc : 0 ≤ (cellCost b : ℤ) := Nat.cast_nonneg _
  have hb : 0 ≤ (b : ℤ) := Nat.cast_nonneg _
  have h1 : ((k:ℤ) + 1) ≤ 3*(k:ℤ)^2 + 3*(k:ℤ) + 1 := by nlinarith
  have h2 : 1 ≤ 3*(k:ℤ)^2 + 3*(k:ℤ) + 1 := by nlinarith
  have h3 : (k:ℤ)^2 ≤ 3*(k:ℤ)^2 + 3*(k:ℤ) + 1 := by nlinarith
  have hsub : (((k+1)^3 - k^3 : ℕ) : ℤ) = 3*(k:ℤ)^2 + 3*(k:ℤ) + 1 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ k) 3)]
    push_cast
    ring
  rw [hsub]
  unfold detLevel
  push_cast
  have m1 : (b:ℤ) * ((k:ℤ)+1) ≤ (3*(k:ℤ)^2 + 3*(k:ℤ) + 1) * (b:ℤ) := by
    have := mul_le_mul_of_nonneg_left h1 hb
    nlinarith
  have m2 : ((2*(b:ℤ)+3) * (productCost b : ℤ)) ≤
      (3*(k:ℤ)^2 + 3*(k:ℤ) + 1) * ((2*(b:ℤ)+3) * (productCost b : ℤ)) := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2*(b:ℤ)+3) * (productCost b : ℤ) by positivity)
    nlinarith
  have m3 : ((k:ℤ)^2 * (cellCost b : ℤ)) ≤
      (3*(k:ℤ)^2 + 3*(k:ℤ) + 1) * ((k:ℤ)^2 * (cellCost b : ℤ)) := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (k:ℤ)^2 * (cellCost b : ℤ) by positivity)
    nlinarith
  nlinarith

theorem productCost_le_perCube (b k : ℕ) : productCost b ≤ perCube b k := by
  have h1 : productCost b ≤ (2*b+1) * productCost b := Nat.le_mul_of_pos_left _ (by omega)
  unfold perCube
  omega

/-- The determinant cost stays within three cubes of the word rate at the
dimension cubed. -/
theorem detCost_le (b k d : ℕ) : detCost b d ≤ 3 * d^3 * perCube b k := by
  have hK : (b + (2*b+3) * productCost b + cellCost b : ℕ) ≤ perCube b k + 2 * productCost b := by
    have h2 : (2*b+3) * productCost b = (2*b+1) * productCost b + 2 * productCost b := by ring
    unfold perCube
    omega
  have hs : ∑ x ∈ Finset.range d, (((x+1)^3 - x^3 : ℕ) : ℤ) = ((d^3 : ℕ) : ℤ) := by
    have hc : ∀ x ∈ Finset.range d,
        (((x+1)^3 - x^3 : ℕ) : ℤ) = (((x+1:ℕ)^3 : ℕ) : ℤ) - ((x^3 : ℕ) : ℤ) := by
      intro x _
      exact Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ x) 3)
    rw [Finset.sum_congr rfl hc, Finset.sum_range_sub (fun x : ℕ => ((x^3 : ℕ) : ℤ))]
    simp
  have key : ((detCost b d : ℕ) : ℤ) ≤ ((d^3 : ℕ) : ℤ) *
      ((b + (2*b+3) * productCost b + cellCost b : ℕ) : ℤ) := by
    unfold detCost
    push_cast
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hcomm : ∑ x ∈ Finset.range d, ((detLevel b (1 + x) : ℕ) : ℤ) =
        ∑ x ∈ Finset.range d, ((detLevel b (x+1) : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.add_comm]
    rw [hcomm]
    calc (∑ x ∈ Finset.range d, ((detLevel b (x+1) : ℕ) : ℤ))
        ≤ ∑ x ∈ Finset.range d, (((x+1)^3 - x^3 : ℕ) : ℤ) *
            ((b + (2*b+3) * productCost b + cellCost b : ℕ) : ℤ) :=
          Finset.sum_le_sum fun x _ => detLevel_le b x
      _ = (∑ x ∈ Finset.range d, (((x+1)^3 - x^3 : ℕ) : ℤ)) *
            ((b + (2*b+3) * productCost b + cellCost b : ℕ) : ℤ) := by
          rw [Finset.sum_mul]
      _ = ((d^3 : ℕ) : ℤ) * ((b + (2*b+3) * productCost b + cellCost b : ℕ) : ℤ) := by
          rw [hs]
  have key2 : ((d^3 : ℕ) : ℤ) * ((b + (2*b+3) * productCost b + cellCost b : ℕ) : ℤ) ≤
      ((d^3 : ℕ) : ℤ) * ((perCube b k + 2 * productCost b : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (by positivity)
  have key3 : ((d^3 : ℕ) : ℤ) * ((perCube b k + 2 * productCost b : ℕ) : ℤ) ≤
      ((d^3 : ℕ) : ℤ) * ((3 * perCube b k : ℕ) : ℤ) := by
    have h3 : perCube b k + 2 * productCost b ≤ 3 * perCube b k := by
      have := productCost_le_perCube b k
      omega
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h3) (by positivity)
  have key4 : ((d^3 : ℕ) : ℤ) * ((3 * perCube b k : ℕ) : ℤ) =
      ((3 * d^3 * perCube b k : ℕ) : ℤ) := by push_cast; ring
  have := key.trans (key2.trans (key3.trans_eq key4))
  exact Nat.cast_le.mp this

end DyadicRank.Bits
