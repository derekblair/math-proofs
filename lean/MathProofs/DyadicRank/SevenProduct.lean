import MathProofs.DyadicRank.TileGrid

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
end DyadicRank.SevenProduct
