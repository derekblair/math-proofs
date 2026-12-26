import MathProofs.DyadicRank.WordBasis
import Mathlib.FieldTheory.Finite.Basic

/-! An implemented determinant and inverse on residue words. The determinant
of a square matrix over a prime field is computed by elimination and expansion
along the first column: a nonzero pivot is found in the first column, the
other rows are cleared below and above it, and the determinant is the signed
pivot times the determinant of the minor. On words of `b` bits the pivot
search is a scan in an explicit order, the rows of the first column: each word
is tested by the zero test of the adder, the word added to the all-ones word
of `b` bits, at `b` columns per tested word. The reciprocal of the pivot and
its negation cost `(2b+1)·productCost`, each cleared entry is one `cell`, and
the two final products cost `productCost` each. The value is the determinant
and the cost is at most `d²(b + (2b+3)·productCost + d·cellCost)` at
dimension `d`. The inverse of a nonsingular matrix is computed by Gauss–Jordan
elimination on the words of the augmented matrix `[A | 1]`, within `4d³`
cubes of the word rate at dimension `d`; its pivots are searched in an explicit
order, the rows in their order and the pending columns of each row in their
order, by the same zero tests. -/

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

/-- The zero test of a word of at most `b` bits: the word added to the
all-ones word of `b` bits carries out of the `b` columns exactly when it is
nonzero. The constant and the read of the carry are wiring; the columns are
the adder's. -/
def zeroTest (b x : ℕ) : Bool × ℕ :=
  let t := adc b x (2^b - 1) 0
  (t.1 < 2^b, t.2)

/-- The zero test of a word that fits `b` bits decides whether it is zero, in
`b` columns. -/
theorem zeroTest_spec (b : ℕ) {x : ℕ} (hx : x < 2^b) : zeroTest b x = (decide (x = 0), b) := by
  have h1 : 2^b - 1 < 2^b := by
    have : 0 < 2^b := pow_pos (by decide) b
    omega
  have h2 := adc_spec b x (2^b - 1) 0 hx h1 (by decide)
  have key : x + (2^b - 1) + 0 < 2^b ↔ x = 0 := by omega
  simp only [zeroTest, h2]
  exact Prod.ext (decide_eq_decide.mpr key) rfl

/-- The pivot search in an explicit order: the first element of a list whose
word is nonzero, by the zero tests of the adder in the order of the list; the
search stops at the pivot, and the first component is the pivot and the second
the columns of the tests. -/
def pivotScan (b : ℕ) (l : List I) (f : I → ℕ) : Option I × ℕ :=
  match l with
  | [] => (none, 0)
  | i :: l =>
    let t := zeroTest b (f i)
    if t.1 then
      let r := pivotScan b l f
      (r.1, t.2 + r.2)
    else (some i, t.2)

/-- The scan in an order returns the first nonzero word of the list. -/
theorem pivotScan_value (b : ℕ) (l : List I) (f : I → ℕ) (hf : ∀ i ∈ l, f i < 2^b) :
    (pivotScan b l f).1 = l.find? (fun i => decide (f i ≠ 0)) := by
  induction l with
  | nil => simp [pivotScan]
  | cons i l ih =>
    have h1 := zeroTest_spec b (hf i List.mem_cons_self)
    have h2 := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    simp only [pivotScan, h1, h2, List.find?_cons, decide_eq_true_eq]
    by_cases h : f i = 0
    · simp [h]
    · simp [h]

/-- The pivot found by a scan is an element of the order. -/
theorem pivotScan_mem {i : I} (b : ℕ) (l : List I) (f : I → ℕ) (h : (pivotScan b l f).1 = some i) :
    i ∈ l := by
  induction l with
  | nil => simp [pivotScan] at h
  | cons j l ih =>
    simp only [pivotScan] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · simp only [Option.some.injEq] at h
      subst h
      simp

/-- The columns of a scan are at most `b` per element of the order: one zero
test per word up to the pivot, or per word when there is no pivot. -/
theorem pivotScan_cost_le (b : ℕ) (l : List I) (f : I → ℕ) : (pivotScan b l f).2 ≤ b * l.length := by
  induction l with
  | nil => simp [pivotScan]
  | cons i l ih =>
    simp only [pivotScan, zeroTest, adc_cost, List.length_cons, Nat.mul_succ]
    split <;> omega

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
minor, the pivot and the sign, at the cost `fee` of the pivot search, the
negated reciprocal, the cleared minor, the recursion and the two products. -/
def detStep (b p : ℕ) (d : ℕ) (W : Matrix (Fin (d+1)) (Fin (d+1)) ℕ) (i : Fin (d+1))
    (fee : ℕ) (q r : ℕ × ℕ) : ℕ × ℕ :=
  let u := times b p (W i 0) b r.1
  let v := times b p (signWord p i.val) b u.1
  (v.1, fee + q.2 + d * d * cellCost b + r.2 + u.2 + v.2)

/-- The determinant of a matrix on words of `b` bits by elimination and
expansion along the first column, with its full-adder columns. The pivot is
the first row of the first column with a nonzero word: the pivot order is the
order of the rows, and every tested word costs the `b` columns of its zero
test. -/
def detW (b p : ℕ) : (d : ℕ) → Matrix (Fin d) (Fin d) ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | d+1, W =>
    match pivotScan b univ.toList (fun i : Fin (d+1) => W i 0) with
    | (none, fee) => (0, fee)
    | (some i, fee) =>
      detStep b p d W i fee (negRecip b p (W i 0))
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
  apply congrArg (ZMod.val : ZMod p → ℕ)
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
    have hn : NeZero p := ⟨hp.out.ne_zero⟩
    have hv : (pivotScan b univ.toList (fun i : Fin (d+1) => (words A) i 0)).1 =
        univ.toList.find? (fun i : Fin (d+1) => decide (A i 0 ≠ 0)) := by
      rw [pivotScan_value b univ.toList (fun i : Fin (d+1) => (words A) i 0)
        (fun i _ => (ZMod.val_lt _).trans_le h)]
      congr 1
    have hc : (pivotScan b univ.toList (fun i : Fin (d+1) => (words A) i 0)).2 ≤ b * (d+1) :=
      (pivotScan_cost_le b _ _).trans_eq (by simp [Finset.length_toList])
    rw [detW]
    rcases hscan : pivotScan b univ.toList (fun i : Fin (d+1) => (words A) i 0) with ⟨c | c, fee⟩
    · rw [hscan] at hv hc
      have hf : univ.toList.find? (fun i : Fin (d+1) => decide (A i 0 ≠ 0)) = none := hv.symm
      have hall : ∀ i : Fin (d+1), A i 0 = 0 := by
        intro i
        have hnone := (List.find?_eq_none.mp hf) i (by simp)
        simp only [Bool.not_eq_true] at hnone
        exact of_not_not (of_decide_eq_false hnone)
      have hd : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hall
      simp only [hd, ZMod.val_zero]
      refine ⟨trivial, ?_⟩
      show fee ≤ detCost b (d+1)
      rw [detCost_succ]
      have h1 : b * (d+1) ≤ detLevel b (d+1) := by
        unfold detLevel
        omega
      exact (hc.trans h1).trans (Nat.le_add_left _ _)
    · rw [hscan] at hv hc
      have hne : A c 0 ≠ 0 := by
        have := List.find?_some hv.symm
        exact of_decide_eq_true this
      obtain ⟨hval, hcost⟩ := ih ((cleared A c).submatrix c.succAbove Fin.succ)
      rw [← clearedWords_spec b h A c hne, words_apply] at hval hcost
      have hu : (times b p (A c 0).val b
          (detW b p d (clearedWords b p d (words A) c (negRecip b p (A c 0).val).1)).1).1 =
          ZMod.val (A c 0 * ((cleared A c).submatrix c.succAbove Fin.succ).det : ZMod p) := by
        rw [hval]
        exact congrArg Prod.fst (times_spec b h _ _)
      have hv2 := det_eq_cleared A c hne
      have hsign : signWord p c.val = ZMod.val ((-1 : ZMod p) ^ (c : ℕ)) := signWord_val c.val
      have hfinal : (detStep b p d (words A) c fee (negRecip b p ((words A) c 0))
          (detW b p d (clearedWords b p d (words A) c (negRecip b p (A c 0).val).1))).1 =
          A.det.val := by
        simp only [detStep]
        rw [words_apply, hu, hsign, times_spec b h _ _, hv2]
        exact congrArg (ZMod.val : ZMod p → ℕ) (mul_assoc _ _ _).symm
      have hcost' : (detStep b p d (words A) c fee (negRecip b p ((words A) c 0))
          (detW b p d (clearedWords b p d (words A) c (negRecip b p (A c 0).val).1))).2 ≤
          detCost b (d+1) := by
        simp only [detStep]
        rw [words_apply]
        have ht1 := times_spec b h (A c 0) ((cleared A c).submatrix c.succAbove Fin.succ).det
        have ht2 := times_spec b h ((-1 : ZMod p) ^ (c : ℕ))
          (A c 0 * ((cleared A c).submatrix c.succAbove Fin.succ).det)
        change fee + (negRecip b p (A c 0).val).2 + d * d * cellCost b +
          (detW b p d (clearedWords b p d (words A) c (negRecip b p (A c 0).val).1)).2 +
          (times b p (A c 0).val b
            (detW b p d (clearedWords b p d (words A) c (negRecip b p (A c 0).val).1)).1).2 +
          (times b p (signWord p c.val) b
            (times b p (A c 0).val b
              (detW b p d (clearedWords b p d (words A) c (negRecip b p (A c 0).val).1)).1).1).2 ≤
          detCost b (d+1)
        rw [congrArg Prod.snd (negRecip_spec b h (A c 0) hne)]
        simp only [times_cost]
        have hs : b * (d+1) + ((2*b+1) * productCost b + d * d * cellCost b +
            (detW b p d (clearedWords b p d (words A) c (negRecip b p (A c 0).val).1)).2 +
            4 * (b+1) * b + 4 * (b+1) * b) ≤ detCost b (d+1) := by
          simpa only [Nat.add_assoc] using detCost_step b d
            (detW b p d (clearedWords b p d (words A) c (negRecip b p (A c 0).val).1)).2 hcost
        have hc' : fee ≤ b * (d+1) := hc
        simpa only [Nat.add_assoc] using (Nat.add_le_add_right hc' _).trans hs
      exact ⟨hfinal, hcost'⟩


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


/-! ### The inverse by Gauss–Jordan

The inverse of a nonsingular matrix over a prime field is computed on words by
Gauss–Jordan elimination on the augmented matrix `[A | 1]`: each pending row
pivots on its first pending nonzero column, the pivot row is scaled by the
reciprocal, and the pivot column is cleared in every other row. The left block
stays the product of the right block and `A`, the right block stays
nonsingular, every finished column holds the unit of its pivot row and the
pivot map is injective, so a pending row always finds a pivot when `A` is
nonsingular, and at the end the right block read along the pivot map is the
inverse. On words of `b` bits the pivot search is a budget of `b` columns per
pending column, the reciprocal costs `2b` products, a scaled row costs `2d`
products and a cleared row `2d` cells, so the inverse costs at most
`b·d² + d·(2d·productCost + (d−1)·2d·cellCost)`, within `4d³` cubes of the
word rate at dimension `d`. -/
section GaussJordan
variable {I : Type} [Fintype I] [DecidableEq I]
set_option linter.unusedSectionVars false

section Field
variable {K : Type} [Field K]

/- The row operations on a field, the invariant and the run. -/

/-- Clear a column of row `k` of `N` against the pivot row `i` with the
multiplier `m`, unless `k` is the pivot row. -/
private def gjClearAcc {J : Type} (m : K) (i k : I) (N : Matrix I J K) : Matrix I J K :=
  if k = i then N else N.updateRow k (N k - m • N i)

/-- The pass over the pivot row changes nothing. -/
private theorem gjClearAcc_self {J : Type} (m : K) (i : I) (N : Matrix I J K) :
    gjClearAcc m i i N = N := by
  simp [gjClearAcc]

/-- The pass over another row clears it. -/
private theorem gjClearAcc_ne {J : Type} (m : K) {i k : I} (N : Matrix I J K) (h : k ≠ i) :
    gjClearAcc m i k N = N.updateRow k (N k - m • N i) := by
  simp [gjClearAcc, h]

/-- The closed form of a pass over a list of rows without repetitions. -/
private theorem gjClear_fold_apply (ms : I → K) (i : I) (l : List I) (hl : l.Nodup)
    (N : Matrix I (I ⊕ I) K) (x : I) (y : I ⊕ I) :
    (l.foldl (fun N k => gjClearAcc (ms k) i k N) N) x y =
      if x ∈ l then (if x = i then N x y else N x y - ms x * N i y) else N x y := by
  induction l generalizing N with
  | nil => simp
  | cons k l ih =>
    obtain ⟨hk, hln⟩ := List.nodup_cons.mp hl
    by_cases hki : k = i
    · have e0 : gjClearAcc (ms k) i k N = N := by rw [hki, gjClearAcc_self]
      rw [List.foldl_cons, e0, ih hln, hki]
      by_cases hxi : x = i
      · simp [hxi]
      · simp [hxi]
    · rw [List.foldl_cons, gjClearAcc_ne (ms k) N hki, ih hln]
      by_cases hxk : x = k
      · subst hxk
        have e1 : (N.updateRow x (N x - ms x • N i)) x y = N x y - ms x * N i y := by
          rw [Matrix.updateRow_self]
          simp
        rw [e1, ite_eq_right hk, ite_eq_left List.mem_cons_self, ite_eq_right hki]
      · have e1 : (N.updateRow k (N k - ms k • N i)) x y = N x y := by
          rw [Matrix.updateRow_apply, ite_eq_right (by simpa using hxk)]
        have e2 : (N.updateRow k (N k - ms k • N i)) i y = N i y := by
          rw [Matrix.updateRow_apply, ite_eq_right (Ne.symm hki)]
        rw [e1, e2]
        simp [hxk]

/-- One Gauss–Jordan step at the pivot `(i, c)` of `M`: scale row `i` by `t`
and clear the pivot column `c` of every other row against the scaled row. -/
def gjStep (t : K) (i c : I) (M : Matrix I (I ⊕ I) K) : Matrix I (I ⊕ I) K :=
  Matrix.of fun x y => if x = i then t * M i y else M x y - M x (.inl c) * (t * M i y)

theorem gjStep_apply (t : K) (i c : I) (M : Matrix I (I ⊕ I) K) (x : I) (y : I ⊕ I) :
    gjStep t i c M x y =
      if x = i then t * M i y else M x y - M x (.inl c) * (t * M i y) := rfl

/-- The step is the pass of the row operations over all the rows. -/
private theorem gjStep_eq_foldl (t : K) (i c : I) (M : Matrix I (I ⊕ I) K) :
    gjStep t i c M =
      (univ.toList : List I).foldl (fun N k => gjClearAcc (M k (.inl c)) i k N)
        (M.updateRow i (fun y => t * M i y)) := by
  ext x y
  rw [gjClear_fold_apply (fun k => M k (.inl c)) i univ.toList (nodup_toList _) _ x y]
  simp only [gjStep, Matrix.of_apply, Finset.mem_toList, Finset.mem_univ, ite_true,
    Matrix.updateRow_apply]
  by_cases hxi : x = i
  · simp [hxi]
  · rw [ite_eq_right (by simpa using hxi), ite_eq_right (by simpa using hxi),
      ite_eq_right (by simpa using hxi)]

/-- The left and right blocks of an augmented matrix. -/
private def augLeft (M : Matrix I (I ⊕ I) K) : Matrix I I K := Matrix.of fun x y => M x (.inl y)
private def augRight (M : Matrix I (I ⊕ I) K) : Matrix I I K := Matrix.of fun x z => M x (.inr z)

/-- The augmented matrix `[A | 1]`. -/
def augment (A : Matrix I I K) : Matrix I (I ⊕ I) K :=
  Matrix.of fun x yz => Sum.elim (A x) (fun z => if x = z then 1 else 0) yz

private theorem augment_inl (A : Matrix I I K) (x y : I) : augment A x (.inl y) = A x y := rfl

private theorem augment_inr (A : Matrix I I K) (x z : I) :
    augment A x (.inr z) = if x = z then 1 else 0 := rfl

private theorem augLeft_augment (A : Matrix I I K) : augLeft (augment A) = A := by
  ext x y
  rfl

private theorem augRight_augment (A : Matrix I I K) : augRight (augment A) = 1 := by
  ext x z
  rfl

/-- The product identity of the blocks, read entry by entry. -/
private theorem augLeft_eq (M : Matrix I (I ⊕ I) K) (A : Matrix I I K)
    (h : ∀ x y, M x (.inl y) = ∑ w, M x (.inr w) * A w y) : augLeft M = augRight M * A := by
  ext x y
  simp only [augLeft, augRight, Matrix.of_apply, Matrix.mul_apply]
  exact h x y

/-- Reading the right block commutes with a pass. -/
private theorem augRight_gjClearAcc (m : K) (i k : I) (N : Matrix I (I ⊕ I) K) :
    augRight (gjClearAcc m i k N) = gjClearAcc m i k (augRight N) := by
  by_cases h : k = i
  · simp [gjClearAcc, h]
  · rw [gjClearAcc_ne _ _ h, gjClearAcc_ne _ _ h]
    ext x z
    simp only [Matrix.updateRow_apply, augRight, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]

/-- Reading the right block commutes with the pass over a list of rows. -/
private theorem augRight_foldl (ms : I → K) (i : I) (l : List I) (N : Matrix I (I ⊕ I) K) :
    augRight (l.foldl (fun N k => gjClearAcc (ms k) i k N) N) =
      l.foldl (fun N k => gjClearAcc (ms k) i k N) (augRight N) := by
  induction l generalizing N with
  | nil => rfl
  | cons k l ih => rw [List.foldl_cons, List.foldl_cons, ← augRight_gjClearAcc, ih]

/-- Reading the right block commutes with a row update. -/
private theorem augRight_updateRow (i : I) (v : I ⊕ I → K) (M : Matrix I (I ⊕ I) K) :
    augRight (M.updateRow i v) = (augRight M).updateRow i (fun z => v (.inr z)) := by
  ext x z
  simp only [Matrix.updateRow_apply, augRight, Matrix.of_apply]

/-- A pass over a row other than the pivot row keeps the determinant. -/
private theorem gjClearAcc_det (m : K) {i k : I} (N : Matrix I I K) (h : k ≠ i) :
    (gjClearAcc m i k N).det = N.det := by
  rw [gjClearAcc_ne m N h]
  have e : N k - m • N i = N k + (-m) • N i := by
    funext y
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact Matrix.det_updateRow_add_smul_self N h _

/-- A pass over a list of rows keeps the determinant. -/
private theorem gjClear_fold_det (ms : I → K) (i : I) (l : List I) (N : Matrix I I K) :
    (l.foldl (fun N k => gjClearAcc (ms k) i k N) N).det = N.det := by
  induction l generalizing N with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldl_cons]
    by_cases hki : k = i
    · rw [hki, gjClearAcc_self, ih]
    · rw [ih, gjClearAcc_det (ms k) N hki]

/-- The step scales the determinant of the right block by `t`. -/
theorem gjStep_det (t : K) (i c : I) (M : Matrix I (I ⊕ I) K) :
    (augRight (gjStep t i c M)).det = t * (augRight M).det := by
  have h1 : augRight (gjStep t i c M) =
      (univ.toList : List I).foldl (fun N k => gjClearAcc (M k (.inl c)) i k N)
        ((augRight M).updateRow i (fun z => t * M i (.inr z))) := by
    rw [gjStep_eq_foldl, augRight_foldl, augRight_updateRow]
  rw [h1, gjClear_fold_det]
  have e : (fun z => t * M i (.inr z)) = t • (augRight M) i := by
    funext z
    rfl
  rw [e, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/-- The product identity is kept by a step. -/
theorem gjStep_prod (A : Matrix I I K) (t : K) (i c : I) (M : Matrix I (I ⊕ I) K)
    (h : ∀ x y, M x (.inl y) = ∑ w, M x (.inr w) * A w y) :
    ∀ x y, gjStep t i c M x (.inl y) = ∑ w, gjStep t i c M x (.inr w) * A w y := by
  intro x y
  simp only [gjStep_apply]
  by_cases hxi : x = i
  · subst hxi
    simp only [ite_true]
    have e : ∀ w : I, t * M x (.inr w) * A w y = t * (M x (.inr w) * A w y) := fun w => by ring
    simp_rw [e, ← Finset.mul_sum]
    rw [h]
  · simp only [hxi, ite_false]
    have e : ∀ w : I, (M x (.inr w) - M x (.inl c) * (t * M i (.inr w))) * A w y =
        M x (.inr w) * A w y - (M x (.inl c) * t) * (M i (.inr w) * A w y) := fun w => by ring
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h, h i y]
    ring

/-- The invariant of Gauss–Jordan on `[A | 1]` at the state `M` with the
remaining columns `cs`, the remaining rows `rs` and the pivot map `π`: the
left block is the right block times `A`, the right block is nonsingular,
every column outside `cs` holds the unit of its pivot row, the pivot rows of
these columns are not pending, the pivot map is injective off `cs`, and as
many columns as rows remain. -/
structure GJInv (A : Matrix I I K) (cs rs : List I) (π : I → I) (M : Matrix I (I ⊕ I) K) :
    Prop where
  prod : ∀ x y, M x (.inl y) = ∑ w, M x (.inr w) * A w y
  det : (augRight M).det ≠ 0
  done : ∀ y, y ∉ cs → ∀ x, M x (.inl y) = if x = π y then 1 else 0
  fresh : ∀ y, y ∉ cs → π y ∉ rs
  inj : ∀ y₁, y₁ ∉ cs → ∀ y₂, y₂ ∉ cs → π y₁ = π y₂ → y₁ = y₂
  len : cs.length = rs.length
  rsnodup : rs.Nodup

theorem augment_inv (A : Matrix I I K) : GJInv A univ.toList univ.toList id (augment A) where
  prod := by
    intro x y
    rw [augment_inl]
    simp_rw [augment_inr]
    have e : ∀ w : I, (if x = w then 1 else 0) = (1 : Matrix I I K) x w :=
      fun w => (Matrix.one_apply).symm
    simp_rw [e]
    calc A x y = ((1 : Matrix I I K) * A) x y := by rw [Matrix.one_mul]
      _ = _ := Matrix.mul_apply (M := (1 : Matrix I I K)) (N := A)
  det := by rw [augRight_augment]; simp
  done := by intro y hy; exact absurd (Finset.mem_toList.mpr (mem_univ y)) hy
  fresh := by intro y hy; exact absurd (Finset.mem_toList.mpr (mem_univ y)) hy
  inj := by intro y₁ hy; exact absurd (Finset.mem_toList.mpr (mem_univ y₁)) hy
  len := rfl
  rsnodup := nodup_toList _

/-- A pending row has a nonzero entry in a pending column when the determinant
of `A` is nonzero. -/
theorem GJInv.pivot {A : Matrix I I K} {cs : List I} {i : I} {rs : List I} {π : I → I}
    {M : Matrix I (I ⊕ I) K} (hA : A.det ≠ 0) (inv : GJInv A cs (i :: rs) π M) :
    ∃ c ∈ cs, M i (.inl c) ≠ 0 := by
  by_contra hcon
  have hall : ∀ c ∈ cs, M i (.inl c) = 0 := fun c hc => not_not.mp fun h => hcon ⟨c, hc, h⟩
  have hrow : ∀ y, augLeft M i y = 0 := by
    intro y
    by_cases hyc : y ∈ cs
    · exact hall y hyc
    · have h1 := inv.done y hyc i
      have h2 : π y ≠ i := fun he => inv.fresh y hyc (by rw [he]; exact List.mem_cons_self)
      simp only [augLeft, Matrix.of_apply]
      rw [h1]
      simp only [Ne.symm h2, ite_false]
  have hd : (augLeft M).det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hrow
  have hm : augLeft M = augRight M * A := augLeft_eq M A inv.prod
  rw [hm, Matrix.det_mul] at hd
  exact mul_ne_zero inv.det hA hd

/-- One step preserves the invariant. -/
theorem GJInv.step {A : Matrix I I K} {cs : List I} {i : I} {rs : List I} {π : I → I}
    {M : Matrix I (I ⊕ I) K} (inv : GJInv A cs (i :: rs) π M) {c : I} (hc : c ∈ cs)
    (hne : M i (.inl c) ≠ 0) :
    GJInv A (cs.erase c) rs (Function.update π c i) (gjStep (M i (.inl c))⁻¹ i c M) := by
  have ht : (M i (.inl c))⁻¹ ≠ 0 := inv_ne_zero hne
  have htid : (M i (.inl c))⁻¹ * M i (.inl c) = 1 := inv_mul_cancel₀ hne
  have hmem : ∀ y, y ∉ cs.erase c → y = c ∨ y ∉ cs := by
    intro y hy
    by_cases hyc : y = c
    · exact Or.inl hyc
    · exact Or.inr fun h => hy ((List.mem_erase_of_ne hyc).mpr h)
  obtain ⟨hrs, hrsn⟩ := List.nodup_cons.mp inv.rsnodup
  refine ⟨gjStep_prod A _ _ _ _ inv.prod, ?_, ?_, ?_, ?_, ?_, hrsn⟩
  · rw [gjStep_det]
    exact mul_ne_zero ht inv.det
  · intro y hy x
    rcases hmem y hy with hyc | hyc
    · have hpi : Function.update π c i y = i := by rw [hyc]; exact Function.update_self c i π
      rw [gjStep_apply, hpi, hyc]
      by_cases hxi : x = i
      · rw [ite_eq_left hxi, ite_eq_left hxi]
        exact htid
      · rw [ite_eq_right hxi, ite_eq_right hxi, htid, mul_one, sub_self]
    · have hyc' : y ≠ c := fun h => hyc (by rw [h]; exact hc)
      have hpi : Function.update π c i y = π y := Function.update_of_ne hyc' i π
      have hne' : π y ≠ i := fun he => inv.fresh y hyc (List.mem_cons.mpr (Or.inl he))
      have hz : M i (.inl y) = 0 := by
        have h1 := inv.done y hyc i
        rw [ite_eq_right (Ne.symm hne')] at h1
        exact h1
      rw [gjStep_apply, hpi]
      by_cases hxi : x = i
      · rw [ite_eq_left hxi, hxi, hz, mul_zero, ite_eq_right (Ne.symm hne')]
      · rw [ite_eq_right hxi, hz, mul_zero, mul_zero, sub_zero]
        exact inv.done y hyc x
  · intro y hy
    rcases hmem y hy with hyc | hyc
    · rw [hyc, Function.update_self]
      exact hrs
    · have hyc' : y ≠ c := fun h => hyc (by rw [h]; exact hc)
      rw [Function.update_of_ne hyc' i π]
      exact fun h => inv.fresh y hyc (List.mem_cons.mpr (Or.inr h))
  · intro y₁ hy₁ y₂ hy₂ he
    rcases hmem y₁ hy₁ with hy₁c | hy₁c
    · rcases hmem y₂ hy₂ with hy₂c | hy₂c
      · rw [hy₁c, hy₂c]
      · rw [hy₁c, Function.update_self,
          Function.update_of_ne (fun h => hy₂c (by rw [h]; exact hc))] at he
        exact absurd (he ▸ (List.mem_cons_self : i ∈ i :: rs)) (inv.fresh y₂ hy₂c)
    · rcases hmem y₂ hy₂ with hy₂c | hy₂c
      · rw [hy₂c, Function.update_self,
          Function.update_of_ne (fun h => hy₁c (by rw [h]; exact hc))] at he
        exact absurd (he.symm ▸ (List.mem_cons_self : i ∈ i :: rs)) (inv.fresh y₁ hy₁c)
      · rw [Function.update_of_ne (fun h => hy₁c (by rw [h]; exact hc)),
          Function.update_of_ne (fun h => hy₂c (by rw [h]; exact hc))] at he
        exact inv.inj y₁ hy₁c y₂ hy₂c he
  · rw [List.length_erase_of_mem hc, inv.len, List.length_cons]
    omega

section Run
variable [DecidableEq K]

/-- Gauss–Jordan on the augmented matrix `[A | 1]`: process the rows of `rs`
in order, each on the remaining columns `cs`, recording in `π` the row that
took each column. A row without a pivot stops the run. -/
def gj : (cs rs : List I) → Matrix I (I ⊕ I) K → (I → I) →
    Matrix I (I ⊕ I) K × (I → I) × List I
  | cs, [], M, π => (M, π, cs)
  | cs, i :: rs, M, π =>
    match cs.find? (fun c => decide (M i (.inl c) ≠ 0)) with
    | none => (M, π, cs)
    | some c => gj (cs.erase c) rs (gjStep (M i (.inl c))⁻¹ i c M) (Function.update π c i)

/-- The run keeps the invariant and ends without pending rows or columns. -/
theorem gj_inv (hA : A.det ≠ 0) : ∀ (cs rs : List I) (M : Matrix I (I ⊕ I) K) (π : I → I),
    GJInv A cs rs π M →
    GJInv A (gj cs rs M π).2.2 [] (gj cs rs M π).2.1 (gj cs rs M π).1 := by
  intro cs rs
  induction rs generalizing cs with
  | nil =>
    intro M π h
    have h0 : cs = [] := List.length_eq_zero_iff.mp (h.len.trans List.length_nil)
    subst h0
    exact ⟨h.prod, h.det, h.done, h.fresh, h.inj, rfl, List.nodup_nil⟩
  | cons i rs ih =>
    intro M π h
    rw [gj]
    cases hf : cs.find? (fun c => decide (M i (.inl c) ≠ 0)) with
    | none =>
      obtain ⟨c, hc, hne⟩ := h.pivot hA
      have h0 := (List.find?_eq_none.mp hf) c hc
      simp only [Bool.not_eq_true] at h0
      exact ((of_decide_eq_false h0) hne).elim
    | some c =>
      have hs := List.find?_some hf
      exact ih _ _ _ (h.step (List.mem_of_find?_eq_some hf) (of_decide_eq_true hs))

/-- The output of a finished run: the right block read along the pivot map. -/
def gjOut (r : Matrix I (I ⊕ I) K × (I → I) × List I) : Matrix I I K :=
  Matrix.of fun y z => r.1 (r.2.1 y) (.inr z)

/-- The output of a finished run is a left inverse of `A`. -/
theorem GJInv.out {A : Matrix I I K} {cs : List I} {π : I → I} {M : Matrix I (I ⊕ I) K}
    (inv : GJInv A cs [] π M) : gjOut (M, π, cs) * A = 1 := by
  have h0 : cs = [] := List.length_eq_zero_iff.mp (inv.len.trans List.length_nil)
  subst h0
  ext y z
  simp only [gjOut, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply]
  rw [← inv.prod (π y) z, inv.done z (by simp) (π y)]
  by_cases hyz : y = z
  · rw [hyz, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hyz, ite_eq_right (fun he => hyz (inv.inj y (by simp) z (by simp) he))]

/-- The output of a run from the augmented matrix is the inverse. -/
theorem gj_out (hA : A.det ≠ 0) {cs rs : List I} {π : I → I} {M : Matrix I (I ⊕ I) K}
    (inv : GJInv A cs rs π M) : gjOut (gj cs rs M π) = A⁻¹ :=
  (Matrix.inv_eq_left_inv (GJInv.out (gj_inv hA cs rs M π inv))).symm

end Run

end Field

section Words
variable {p : ℕ} [hp : Fact p.Prime]

/- The run on words and the inverse on words. -/

/-- The words of the augmented matrix `[W | 1]`. -/
def augWords (W : Matrix I I ℕ) : Matrix I (I ⊕ I) ℕ :=
  Matrix.of fun x yz => Sum.elim (W x) (fun z => if x = z then 1 else 0) yz

/-- The words of the augmented matrix are the augmented words. -/
private theorem augWords_spec (A : Matrix I I (ZMod p)) :
    augWords (words A) = words (augment A) := by
  ext x yz
  cases yz with
  | inl y => rfl
  | inr z =>
    simp only [augWords, Matrix.of_apply, words, Matrix.map_apply, augment, Sum.elim_inr]
    by_cases hxz : x = z
    · rw [ite_eq_left hxz, ite_eq_left hxz, ZMod.val_one'' hp.out.ne_one]
    · rw [ite_eq_right hxz, ite_eq_right hxz, ZMod.val_zero]

/-- The columns of the products of a scaled row: two products per row of the
two blocks. -/
def gjScaleCost (b d : ℕ) : ℕ := 2 * d * productCost b

/-- The columns of the cells of a cleared row: two cells per row. -/
def gjClearCost (b d : ℕ) : ℕ := 2 * d * cellCost b

/-- The columns of one step at a matrix of `d` rows: the scaled pivot row and
the `d - 1` cleared rows. -/
def gjStepCost (b d : ℕ) : ℕ := gjScaleCost b d + (d - 1) * gjClearCost b d

/-- A row scaled by the word `q`, with the columns of its products: one
per entry. -/
def gjScaleWords (b p q : ℕ) (r : I ⊕ I → ℕ) : (I ⊕ I → ℕ) × ℕ :=
  let u := fun y => times b p q b (r y)
  (fun y => (u y).1, ∑ y, (u y).2)

/-- A row cleared against the pivot row `v` with the multiplier `m`, with the
columns of its cells: one per entry. -/
def gjClearWords (b p : ℕ) (m : ℕ) (v r : I ⊕ I → ℕ) : (I ⊕ I → ℕ) × ℕ :=
  let u := fun y => cell b p (r y) m (v y) (p-1)
  (fun y => (u y).1, ∑ y, (u y).2)

private theorem gjScaleWords_spec (b : ℕ) (h : p ≤ 2^b) (t : ZMod p) (r : I ⊕ I → ZMod p) :
    gjScaleWords b p t.val (fun y => (r y).val) =
      (fun y => ZMod.val (t * r y), gjScaleCost b (Fintype.card I)) := by
  have e1 : ∀ y, ((fun y => times b p t.val b ((r y).val)) y).1 = ZMod.val (t * r y) :=
    fun y => congrArg Prod.fst (times_spec b h _ _)
  have e2 : ∀ y, ((fun y => times b p t.val b ((r y).val)) y).2 = productCost b :=
    fun y => times_cost b p _ _ _
  simp only [gjScaleWords, e1, e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, Nat.cast_id, gjScaleCost, productCost]
  exact Prod.ext rfl (by ring)

private theorem gjClearWords_spec (b : ℕ) (h : p ≤ 2^b) (m : ZMod p)
    (v r : I ⊕ I → ZMod p) :
    gjClearWords b p m.val (fun y => (v y).val) (fun y => (r y).val) =
      (fun y => ZMod.val (r y - m * v y), gjClearCost b (Fintype.card I)) := by
  have e1 : ∀ y, ((fun y => cell b p (r y).val m.val (v y).val (p-1)) y).1 =
      ZMod.val (r y - m * v y) := by
    intro y
    have hc := cell_spec b h (r y) m (v y) (-1 : ZMod p)
    rw [neg_one_word (p := p)] at hc
    show ((cell b p (r y).val m.val (v y).val (p-1)).1) = _
    rw [congrArg Prod.fst hc, show r y + m * v y * (-1) = r y - m * v y from by ring]
  have e2 : ∀ y, ((fun y => cell b p (r y).val m.val (v y).val (p-1)) y).2 = cellCost b :=
    fun y => cell_cost b p _ _ _ _
  simp only [gjClearWords, e1, e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, Nat.cast_id, gjClearCost]
  exact Prod.ext rfl (by ring)

/-- The columns of a scaled row do not depend on its words. -/
private theorem gjScaleWords_columns (b p q : ℕ) (r : I ⊕ I → ℕ) :
    (gjScaleWords b p q r).2 = gjScaleCost b (Fintype.card I) := by
  simp only [gjScaleWords, times_cost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, Nat.cast_id, gjScaleCost, productCost]
  ring

/-- The columns of a cleared row do not depend on its words. -/
private theorem gjClearWords_columns (b p m : ℕ) (v r : I ⊕ I → ℕ) :
    (gjClearWords b p m v r).2 = gjClearCost b (Fintype.card I) := by
  simp only [gjClearWords, cell_cost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, Nat.cast_id, gjClearCost]
  ring

/-- One Gauss–Jordan step on words at the pivot `(i, c)`: scale row `i` by the
word `q`, then clear the pivot column `c` of every other row against the
scaled row with its own pivot entry as the multiplier; the second component
is the columns of the products and of the cells. -/
def gjStepW (b p : ℕ) (q : ℕ) (i c : I) (W : Matrix I (I ⊕ I) ℕ) :
    Matrix I (I ⊕ I) ℕ × ℕ :=
  let s := gjScaleWords b p q (W i)
  let r : I → (I ⊕ I → ℕ) × ℕ := fun k => gjClearWords b p (W k (.inl c)) s.1 (W k)
  (Matrix.of fun x y => if x = i then s.1 y else (r x).1 y, s.2 + ∑ k ∈ univ.erase i, (r k).2)

/-- The columns of a step do not depend on its words: the scaled pivot row
and one cleared row per other row. -/
theorem gjStepW_columns (b p q : ℕ) (i c : I) (W : Matrix I (I ⊕ I) ℕ) :
    (gjStepW b p q i c W).2 = gjStepCost b (Fintype.card I) := by
  simp only [gjStepW, gjScaleWords_columns, gjClearWords_columns, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem, Finset.mem_univ, card_univ, Nat.cast_id, gjStepCost]

/-- The step on words is the step on the field matrix, with its columns. -/
theorem gjStepW_spec (b : ℕ) (h : p ≤ 2^b) (t : ZMod p) (i c : I)
    (M : Matrix I (I ⊕ I) (ZMod p)) :
    gjStepW b p t.val i c (words M) = (words (gjStep t i c M), gjStepCost b (Fintype.card I)) :=
  by
  have hs : gjScaleWords b p t.val ((words M) i) =
      (fun y => ZMod.val (t * M i y), gjScaleCost b (Fintype.card I)) :=
    gjScaleWords_spec b h t (M i)
  have hr : ∀ k : I, gjClearWords b p ((words M) k (.inl c)) (fun y => ZMod.val (t * M i y))
      ((words M) k) = (fun y => ZMod.val (M k y - M k (.inl c) * (t * M i y)),
        gjClearCost b (Fintype.card I)) :=
    fun k => gjClearWords_spec b h (M k (.inl c)) (fun y => t * M i y) (M k)
  simp only [gjStepW, hs, hr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem,
    Finset.mem_univ, card_univ, Nat.cast_id, gjStepCost]
  apply Prod.ext
  · ext x y
    simp only [words, Matrix.map_apply, gjStep_apply, Matrix.of_apply]
    by_cases hxi : x = i
    · subst hxi
      simp
    · simp [hxi]
  · ring

/-- Gauss–Jordan on the words of `[A | 1]`: the run of `gj` on words, with the
columns of the pivot searches, the products and the cells. The pivot order of
a row is the order of its pending columns; every tested word costs the `b`
columns of its zero test. -/
def gjW (b p : ℕ) : (cs rs : List I) → Matrix I (I ⊕ I) ℕ → (I → I) →
    (Matrix I (I ⊕ I) ℕ × (I → I) × List I) × ℕ
  | cs, [], W, π => ((W, π, cs), 0)
  | cs, i :: rs, W, π =>
    match pivotScan b cs (fun c => W i (.inl c)) with
    | (none, fee) => ((W, π, cs), fee)
    | (some c, fee) =>
      let u := gjStepW b p (reciprocal b p (W i (.inl c))).1 i c W
      let t := gjW b p (cs.erase c) rs u.1 (Function.update π c i)
      (t.1, fee + u.2 + t.2)

/-- The run on words is the run on the field matrix. -/
theorem gjW_spec (b : ℕ) (h : p ≤ 2^b) : ∀ (cs rs : List I) (M : Matrix I (I ⊕ I) (ZMod p))
    (π : I → I), (gjW b p cs rs (words M) π).1 =
      (words (gj cs rs M π).1, (gj cs rs M π).2.1, (gj cs rs M π).2.2) := by
  intro cs rs
  induction rs generalizing cs with
  | nil => intro M π; rfl
  | cons i rs ih =>
    intro M π
    have he : (fun c => decide ((words M) i (.inl c) ≠ 0)) =
        fun c => decide (M i (.inl c) ≠ 0) := by
      funext c
      simp only [words, Matrix.map_apply]
      exact decide_eq_decide.mpr (by simp [ZMod.val_eq_zero])
    have hn : NeZero p := ⟨hp.out.ne_zero⟩
    have hv : (pivotScan b cs (fun c => (words M) i (.inl c))).1 =
        cs.find? (fun c => decide (M i (.inl c) ≠ 0)) := by
      rw [pivotScan_value b cs (fun c => (words M) i (.inl c))
        (fun c _ => (ZMod.val_lt _).trans_le h)]
      congr 1
    simp only [gjW, gj]
    rcases hscan : pivotScan b cs (fun c => (words M) i (.inl c)) with ⟨c | c, fee⟩
    · rw [hscan] at hv
      rw [← hv]
    · rw [hscan] at hv
      have hv' : cs.find? (fun c => decide (M i (.inl c) ≠ 0)) = some c := by
        simpa using hv.symm
      have hne : M i (.inl c) ≠ 0 := by
        have h1 := List.find?_some (p := fun c => decide (M i (.inl c) ≠ 0)) (a := c) hv'
        exact of_decide_eq_true h1
      rw [hv']
      show (gjW b p (cs.erase c) rs (gjStepW b p (reciprocal b p (words M i (Sum.inl c))).1 i c
          (words M)).1 (Function.update π c i)).1 =
        (words (gj (cs.erase c) rs (gjStep (M i (Sum.inl c))⁻¹ i c M) (Function.update π c i)).1,
         (gj (cs.erase c) rs (gjStep (M i (Sum.inl c))⁻¹ i c M) (Function.update π c i)).2.1,
         (gj (cs.erase c) rs (gjStep (M i (Sum.inl c))⁻¹ i c M) (Function.update π c i)).2.2)
      rw [words_apply, reciprocal_spec b h _ hne, gjStepW_spec b h _ _ _ _]
      exact ih (cs.erase c) _ (Function.update π c i)

/-- The columns of a run with as many pending columns as rows: at most one
step per row and the pivot searches, at most `b` columns per row and column. -/
theorem gjW_cost (b p : ℕ) : ∀ (rs cs : List I) (W : Matrix I (I ⊕ I) ℕ) (π : I → I),
    cs.length = rs.length →
    (gjW b p cs rs W π).2 ≤
      rs.length * gjStepCost b (Fintype.card I) + b * rs.length * rs.length := by
  intro rs
  induction rs with
  | nil => intro cs W π _; simp [gjW]
  | cons i rs ih =>
    intro cs W π hlen
    have hl : cs.length = rs.length + 1 := by rw [hlen]; simp
    simp only [gjW]
    rcases hscan : pivotScan b cs (fun c => W i (.inl c)) with ⟨c | c, fee⟩
    · have hf' := congrArg Prod.snd hscan
      have hf : fee ≤ b * cs.length := by
        have h := hf'.symm.trans_le (pivotScan_cost_le b cs _)
        exact h
      have h1 : b * (rs.length + 1) ≤ b * (rs.length + 1) * (rs.length + 1) := by
        calc b * (rs.length + 1) ≤ b * (rs.length + 1) * 1 := by simp
          _ ≤ b * (rs.length + 1) * (rs.length + 1) :=
            Nat.mul_le_mul_left _ (show 1 ≤ rs.length + 1 by omega)
      rw [hl] at hf
      show fee ≤ (i :: rs).length * gjStepCost b (Fintype.card I) +
        b * (i :: rs).length * (i :: rs).length
      rw [List.length_cons]
      exact (hf.trans h1).trans (Nat.le_add_left _ _)
    · have hf' := congrArg Prod.snd hscan
      have hf : fee ≤ b * cs.length := by
        have h := hf'.symm.trans_le (pivotScan_cost_le b cs _)
        exact h
      have hm : c ∈ cs := pivotScan_mem b cs _ ((congrArg Prod.fst hscan).trans rfl)
      have hl' : (cs.erase c).length = rs.length := by
        rw [List.length_erase_of_mem hm, hl]; simp
      have h2 := ih (cs.erase c) (gjStepW b p (reciprocal b p (W i (.inl c))).1 i c W).1
        (Function.update π c i) hl'
      have hs := gjStepW_columns b p (reciprocal b p (W i (.inl c))).1 i c W
      show fee + (gjStepW b p (reciprocal b p (W i (.inl c))).1 i c W).2 +
          (gjW b p (cs.erase c) rs (gjStepW b p (reciprocal b p (W i (.inl c))).1 i c W).1
            (Function.update π c i)).2 ≤ _
      refine (Nat.add_le_add_left h2 _).trans ?_
      rw [hl] at hf
      refine (Nat.add_le_add_right (Nat.add_le_add_right hf _) _).trans ?_
      rw [hs, List.length_cons]
      calc b * (rs.length + 1) + gjStepCost b (Fintype.card I) +
            (rs.length * gjStepCost b (Fintype.card I) + b * rs.length * rs.length)
          = (rs.length * gjStepCost b (Fintype.card I) + gjStepCost b (Fintype.card I)) +
            (b * rs.length * rs.length + b * rs.length + b) := by ring
        _ ≤ (rs.length * gjStepCost b (Fintype.card I) + gjStepCost b (Fintype.card I)) +
            (b * rs.length * rs.length + 2 * (b * rs.length) + b) := by
              have h3 : b * rs.length ≤ 2 * (b * rs.length) :=
                Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)
              exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left h3 _) _) _
        _ = (rs.length + 1) * gjStepCost b (Fintype.card I) +
            b * (rs.length + 1) * (rs.length + 1) := by ring

/-- The columns of the inverse on words at `d` rows: at most `d` steps and
the pivot searches, `b` columns per row and column. -/
def invertCost (b d : ℕ) : ℕ := b * d * d + d * gjStepCost b d

/-- The inverse cost stays within four cubes of the word rate. -/
theorem invertCost_le (b k d : ℕ) : invertCost b d ≤ 4 * d^3 * perCube b k := by
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    simp [invertCost, gjStepCost]
  · have hdd : d * d ≤ d ^ 3 := by
      have h := Nat.pow_le_pow_right hd (show 2 ≤ 3 by decide)
      simpa [pow_two] using h
    have hA : b * (d * d) ≤ 4 * d^3 * b := by
      calc b * (d * d) ≤ b * d^3 := Nat.mul_le_mul_left _ hdd
        _ = d^3 * b := by ring
        _ ≤ 4 * (d^3 * b) := Nat.le_mul_of_pos_left _ (show 0 < 4 by decide)
        _ = 4 * d^3 * b := by ring
    have hB : 2 * d * d * productCost b ≤ 4 * d^3 * ((2*b+1) * productCost b) := by
      have h1 : 2 * d * d ≤ 4 * d^3 * (2*b+1) := by
        calc 2 * d * d = 2 * (d * d) := by ring
          _ ≤ 2 * d^3 := Nat.mul_le_mul_left _ hdd
          _ ≤ 2 * (2 * d^3) := Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)
          _ = 4 * d^3 := by ring
              _ ≤ (4 * d^3) * (2*b+1) :=
            Nat.le_mul_of_pos_right _ (show 0 < 2 * b + 1 by omega)
      calc 2 * d * d * productCost b ≤ (4 * d^3 * (2*b+1)) * productCost b :=
          Nat.mul_le_mul_right _ h1
        _ = _ := by ring
    have hC : 2 * (d * d) * d * cellCost b ≤ 4 * d^3 * cellCost b := by
      have h1 : 2 * d^3 ≤ 4 * d^3 := by
        calc 2 * d^3 ≤ 2 * (2 * d^3) := Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)
          _ = 4 * d^3 := by ring
      calc 2 * (d * d) * d * cellCost b = (2 * d^3) * cellCost b := by ring
        _ ≤ (4 * d^3) * cellCost b := Nat.mul_le_mul_right _ h1
    have hpc : b + (2*b+1) * productCost b + cellCost b ≤ perCube b k := by
      unfold perCube
      omega
    calc invertCost b d =
        b * d * d + d * (2 * d * productCost b + (d - 1) * (2 * d * cellCost b)) := rfl
      _ ≤ b * d * d + d * (2 * d * productCost b + d * (2 * d * cellCost b)) :=
        Nat.add_le_add_left
          (Nat.mul_le_mul_left _
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le d 1)) _)) _
      _ = b * (d * d) + 2 * d * d * productCost b + 2 * (d * d) * d * cellCost b := by ring
      _ ≤ 4 * d^3 * b + 4 * d^3 * ((2*b+1) * productCost b) + 4 * d^3 * cellCost b :=
        Nat.add_le_add (Nat.add_le_add hA hB) hC
      _ = 4 * d^3 * (b + (2*b+1) * productCost b + cellCost b) := by ring
      _ ≤ 4 * d^3 * perCube b k := Nat.mul_le_mul_left _ hpc

/-- The output of a run on words: the words of the right block read along
the pivot map. -/
def gjOutW (t : Matrix I (I ⊕ I) ℕ × (I → I) × List I) : Matrix I I ℕ :=
  Matrix.of fun y z => t.1 (t.2.1 y) (.inr z)

/-- The output on words is the output on the field matrix. -/
private theorem gjOutW_words (M : Matrix I (I ⊕ I) (ZMod p)) (π : I → I) (cs : List I) :
    gjOutW (words M, π, cs) = words (gjOut (M, π, cs)) := rfl

/-- The inverse on words: Gauss–Jordan on the words of `[A | 1]`, read out
along the pivot map, with its columns. -/
def invert (b p : ℕ) (W : Matrix I I ℕ) : Matrix I I ℕ × ℕ :=
  let t := gjW b p univ.toList univ.toList (augWords W) id
  (gjOutW t.1, t.2)

/-- The columns of the inverse stay within the inverse cost. -/
theorem invert_cost (b p : ℕ) (W : Matrix I I ℕ) :
    (invert b p W).2 ≤ invertCost b (Fintype.card I) := by
  have h := gjW_cost b p univ.toList univ.toList (augWords W) id rfl
  rw [length_toList, card_univ] at h
  simp only [invert]
  exact h.trans_eq (by simp [invertCost]; ring)

/-- The words of the inverse: for a nonsingular matrix over a prime field,
the inverse on words is the inverse. -/
theorem invert_val (b : ℕ) (h : p ≤ 2^b) (A : Matrix I I (ZMod p)) (hA : A.det ≠ 0) :
    (invert b p (words A)).1 = words A⁻¹ := by
  have hs := gjW_spec b h univ.toList univ.toList (augment A) id
  simp only [invert]
  rw [augWords_spec, hs]
  rw [gjOutW_words]
  have e : gjOut ((gj univ.toList univ.toList (augment A) id).1,
      (gj univ.toList univ.toList (augment A) id).2.1,
      (gj univ.toList univ.toList (augment A) id).2.2) =
      gjOut (gj univ.toList univ.toList (augment A) id) := rfl
  rw [e, ← gj_out hA (augment_inv A)]

end Words

end GaussJordan
