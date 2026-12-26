import MathProofs.DyadicRank.TileGrid
import MathProofs.DyadicRank.FermatRec

/-! Seven recursive products on explicitly split finite indices.
The tally counts scalar ring operations with each named product shared. -/
namespace DyadicRank.SevenProduct
open Matrix
variable {R : Type} [Ring R] {n : ℕ}

abbrev Sq (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R
abbrev Block (R : Type) (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R

def stage (f : Sq R n → Sq R n → Sq R n × ℕ)
    (a b c d e g h k : Sq R n) : Block R n × ℕ :=
  let x := f (a+d) (e+k)
  let y := f (c+d) e
  let z := f a (g-k)
  let u := f d (h-e)
  let v := f (a+b) k
  let w := f (c-a) (e+g)
  let t := f (b-d) (h+k)
  (fromBlocks (x.1+u.1-v.1+t.1) (z.1+v.1) (y.1+u.1) (x.1-y.1+z.1+w.1),
    x.2+y.2+z.2+u.2+v.2+w.2+t.2 + (10+8)*n^2)

theorem stage_spec (f : Sq R n → Sq R n → Sq R n × ℕ) (q : ℕ)
    (hf : ∀ A B, f A B = (A*B,q)) (a b c d e g h k : Sq R n) :
    stage f a b c d e g h k =
      (fromBlocks a b c d * fromBlocks e g h k, 7*q+18*n^2) := by
  simp only [stage, hf, fromBlocks_multiply]
  congr 1
  · congr 1 <;> noncomm_ring
  · ring

def halves (m : ℕ) : Fin (2^m) ⊕ Fin (2^m) ≃ Fin (2^(m+1)) :=
  finSumFinEquiv.trans (finCongr (by simp [pow_succ, mul_two]))

def cost : ℕ → ℕ
  | 0 => 1
  | m+1 => 7*cost m+18*(2^m)^2

def run : (m : ℕ) → Sq R (2^m) → Sq R (2^m) → Sq R (2^m) × ℕ
  | 0, A, B => (A*B, 1)
  | m+1, A, B =>
    let s := halves m
    let X := A.submatrix s s
    let Y := B.submatrix s s
    let r := stage (run m) X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
      Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂
    (r.1.submatrix s.symm s.symm, r.2)

theorem run_spec (m : ℕ) (A B : Sq R (2^m)) :
    run m A B = (A*B, cost m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [run, stage_spec _ _ ih, fromBlocks_toBlocks, submatrix_mul_equiv,
      submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, cost]

theorem cost_exact (m : ℕ) : cost m + 6*4^m = 7*7^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [cost, pow_succ (4:ℕ), pow_succ (7:ℕ), ← pow_mul, mul_comm m, pow_mul]
    norm_num only [show (2:ℕ)^2 = 4 by decide]
    linarith


def pad (d : ℕ) (A : Sq R n) : Sq R d :=
  of fun i j => if hi : i.val < n then
    if hj : j.val < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

theorem crop_mul {d : ℕ} (h : n ≤ d) (A B : Sq R n) :
    (pad d A * pad d B).submatrix (Fin.castLE h) (Fin.castLE h) = A*B := by
  ext i j
  rw [submatrix_apply, mul_apply, mul_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro k hk
    have hn : ¬ k.val < n := fun hl => hk ⟨⟨k.val, hl⟩, rfl⟩
    simp [pad, hn]
  · intro k
    simp [pad]

def product (A B : Sq R n) : Sq R n × ℕ :=
  let m := Nat.clog 2 n
  let i := Fin.castLE (Nat.le_pow_clog (show 1 < 2 by decide) n)
  let r := run m (pad (2^m) A) (pad (2^m) B)
  (r.1.submatrix i i, r.2)

theorem product_spec (A B : Sq R n) :
    (product A B).1 = A*B ∧ (product A B).2 + 6*4^(Nat.clog 2 n) =
      7*7^(Nat.clog 2 n) := by
  simp only [product, run_spec, crop_mul, cost_exact, and_self]

theorem rate {w : ℝ} (hw : 0 ≤ w) (h7 : 7 ≤ (2:ℝ)^w) (hn : 0 < n) :
    ((cost (Nat.clog 2 n) + n^2 : ℕ) : ℝ) ≤ 7 * 2^w * (n:ℝ)^w := by
  let m := Nat.clog 2 n
  have hs : n^2 ≤ 4^m := by
    calc
      _ ≤ (2^m)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
      _ = _ := by rw [← pow_mul, mul_comm m, pow_mul, show (2:ℕ)^2 = 4 by decide]
  have hu : (2:ℝ)^m ≤ 2*n := by exact_mod_cast (Fermat.two_pow_clog_lt hn).le
  have hc : cost m + n^2 ≤ 7*7^m := by have := cost_exact m; omega
  calc
    _ ≤ (7:ℝ)*7^m := by exact_mod_cast hc
    _ ≤ 7*((2:ℝ)^w)^m := by gcongr
    _ = 7*((2:ℝ)^m)^w := by
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm w, Real.rpow_natCast_mul (by norm_num)]
    _ ≤ 7*(2*(n:ℝ))^w := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]

open TileGrid
variable {a c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (A : Matrix (Fin a) (Fin d) R) (B : Matrix (Fin d) (Fin c) R)
    (C : Matrix (Fin a) (Fin c) R)

def grid (q : Fin (count a d)) (s : Fin (count c d)) : Sq R d × ℕ :=
  let r := product (A.submatrix (index ha q) id) (B.submatrix id (index hc s))
  (r.1 + C.submatrix (index ha q) (index hc s), r.2 + d^2)

theorem read_grid (hd : 0 < d) (i : Fin a) (j : Fin c) :
    (grid ha hc A B C (block hd i) (block hd j)).1 (lane hd i) (lane hd j) =
      (A*B+C) i j := by
  simp only [grid, product, run_spec, crop_mul, ← Matrix.submatrix_mul A B _ id _
    Function.bijective_id, Matrix.add_apply, submatrix_apply, index_block]

theorem grid_rate {w : ℝ} (hw : 0 ≤ w) (h7 : 7 ≤ (2:ℝ)^w) (hd : 0 < d) :
    ((∑ q, ∑ s, (grid ha hc A B C q s).2 : ℕ) : ℝ) ≤
      TileController.price w (a,c,d) * (7*2^w) := by
  simp only [grid, product, run_spec, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, count_eq a hd, count_eq c hd]
  unfold TileController.price tiled blocks
  rw [← Nat.mul_assoc, Nat.cast_mul, mul_assoc, mul_comm ((d:ℝ)^w)]
  apply mul_le_mul_of_nonneg_left (rate hw h7 hd)
  positivity

end DyadicRank.SevenProduct
