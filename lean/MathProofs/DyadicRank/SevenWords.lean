import MathProofs.DyadicRank.SevenProduct
import MathProofs.DyadicRank.WordField

/-! Modular arithmetic for the seven-product grid. Static column budgets
allow a multiplication by minus one for each subtraction. -/
namespace DyadicRank.SevenWords
open Matrix SevenProduct Bits
variable {p b n : ℕ} [Fact p.Prime]

def words {I J : Type} (A : Matrix I J (ZMod p)) := A.map ZMod.val

def add (b p : ℕ) (A B : Sq ℕ n) : Sq ℕ n :=
  of fun i j => (plus b p (A i j) (B i j)).1

def sub (b p : ℕ) (A B : Sq ℕ n) : Sq ℕ n :=
  of fun i j => (plus b p (A i j) (times b p (p-1) b (B i j)).1).1

def price (b : ℕ) := productCost b + 2*(b+1)

theorem scalar (hp : p ≤ 2^b) (x y : ZMod p) :
    let z := times b p (p-1) b y.val
    let t := plus b p x.val z.1
    t.1 = (x-y).val ∧ z.2+t.2 = price b := by
  simp only [← neg_one_word (p := p),times_spec b hp,plus_spec b hp,neg_one_mul,
    sub_eq_add_neg,price,productCost,and_self]

theorem add_ok (hp : p ≤ 2^b) (A B : Sq (ZMod p) n) :
    add b p (words A) (words B) = words (A+B) := by
  ext i j
  simp [add,words,plus_spec b hp]

theorem sub_ok (hp : p ≤ 2^b) (A B : Sq (ZMod p) n) :
    sub b p (words A) (words B) = words (A-B) := by
  ext i j
  exact (scalar hp (A i j) (B i j)).1

def step (b p : ℕ) (f : Sq ℕ n → Sq ℕ n → Sq ℕ n)
    (a b' c d e g h k : Sq ℕ n) : Block ℕ n :=
  let plusW := add b p
  let minusW := sub b p
  let x := f (plusW a d) (plusW e k)
  let y := f (plusW c d) e
  let z := f a (minusW g k)
  let u := f d (minusW h e)
  let v := f (plusW a b') k
  let w := f (minusW c a) (plusW e g)
  let t := f (minusW b' d) (plusW h k)
  fromBlocks (plusW (minusW (plusW x u) v) t) (plusW z v) (plusW y u)
    (plusW (plusW (minusW x y) z) w)

theorem step_ok (hp : p ≤ 2^b) (f : Sq ℕ n → Sq ℕ n → Sq ℕ n)
    (hf : ∀ A B : Sq (ZMod p) n, f (words A) (words B) = words (A*B))
    (a b' c d e g h k : Sq (ZMod p) n) :
    step b p f (words a) (words b') (words c) (words d) (words e) (words g)
      (words h) (words k) = words (fromBlocks a b' c d * fromBlocks e g h k) := by
  have ht := congrArg Prod.fst (stage_spec (fun A B => (A*B,0)) 0
    (fun _ _ => rfl) a b' c d e g h k)
  simp only [stage] at ht
  rw [← ht]
  simp only [step,add_ok hp,sub_ok hp,hf]
  ext (i|i) (j|j) <;> rfl

def mul (b p : ℕ) : (m : ℕ) → Sq ℕ (2^m) → Sq ℕ (2^m) → Sq ℕ (2^m)
  | 0, A, B => of fun i j => (times b p (A i j) b (B i j)).1
  | m+1, A, B =>
    let s := halves m
    let X := A.submatrix s s
    let Y := B.submatrix s s
    let r := step b p (mul b p m) X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
      Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂
    r.submatrix s.symm s.symm

theorem mul_ok (hp : p ≤ 2^b) (m : ℕ) (A B : Sq (ZMod p) (2^m)) :
    mul b p m (words A) (words B) = words (A*B) := by
  induction m with
  | zero =>
    ext i j
    have hi : i = 0 := by apply Fin.ext; simp at *
    have hj : j = 0 := by apply Fin.ext; simp at *
    simp [hi,hj,mul,words,times_spec b hp,Matrix.mul_apply]
  | succ m ih =>
    let X := A.submatrix (halves m) (halves m)
    let Y := B.submatrix (halves m) (halves m)
    have h := step_ok hp _ ih X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
      Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂
    rw [fromBlocks_toBlocks,fromBlocks_toBlocks] at h
    have t := congrArg (fun M => M.submatrix (halves m).symm (halves m).symm) h
    simp only [X,Y,submatrix_mul_equiv] at t
    exact t.trans (by ext i j; simp [words])

def padded (d : ℕ) (A : Sq ℕ n) : Sq ℕ d :=
  of fun i j => if hi : i.val < n then
    if hj : j.val < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

theorem padded_ok (d : ℕ) (A : Sq (ZMod p) n) :
    padded d (words A) = words (pad d A) := by
  ext i j
  simp only [padded,words,pad,map_apply,of_apply]
  split_ifs <;> simp

def square (b p : ℕ) (A B : Sq ℕ n) :=
  let m := Nat.clog 2 n
  let i := Fin.castLE (Nat.le_pow_clog (show 1 < 2 by decide) n)
  (mul b p m (padded (2^m) A) (padded (2^m) B)).submatrix i i

theorem square_ok (hp : p ≤ 2^b) (A B : Sq (ZMod p) n) :
    square b p (words A) (words B) = words (A*B) := by
  simp only [square,padded_ok,mul_ok hp]
  exact congrArg words (crop_mul (Nat.le_pow_clog (by decide) n) A B)

def columns (b : ℕ) : ℕ → ℕ
  | 0 => productCost b
  | m+1 => 7*columns b m + (12*(2*(b+1))+6*price b)*(2^m)^2

theorem columns_le (b m : ℕ) : columns b m ≤ cost m * price b := by
  induction m with
  | zero => simp [columns,cost,price]
  | succ m ih =>
    rw [columns,cost,add_mul (7*cost m),mul_assoc 7,mul_right_comm 18]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih)
      (Nat.mul_le_mul_right _ (by unfold price; omega))

open TileGrid
variable {a c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (A : Matrix (Fin a) (Fin d) (ZMod p)) (B : Matrix (Fin d) (Fin c) (ZMod p))
    (C : Matrix (Fin a) (Fin c) (ZMod p))

def tile (b p : ℕ) (f : Sq ℕ d → Sq ℕ d → Sq ℕ d)
    (X : Matrix (Fin a) (Fin d) ℕ) (Y : Matrix (Fin d) (Fin c) ℕ)
    (Z : Matrix (Fin a) (Fin c) ℕ) (q : Fin (count a d)) (s : Fin (count c d)) :=
  add b p (f (X.submatrix (index ha q) id) (Y.submatrix id (index hc s)))
    (Z.submatrix (index ha q) (index hc s))

theorem read_tile (hp : p ≤ 2^b) (hd : 0 < d) (f : Sq ℕ d → Sq ℕ d → Sq ℕ d)
    (hf : ∀ X Y : Sq (ZMod p) d, f (words X) (words Y) = words (X*Y))
    (i : Fin a) (j : Fin c) :
    tile ha hc b p f (words A) (words B) (words C) (block hd i) (block hd j)
      (lane hd i) (lane hd j) = ((A*B+C) i j).val := by
  let u := index ha (block hd i)
  let v := index hc (block hd j)
  change add b p (f (words (A.submatrix u id)) (words (B.submatrix id v)))
    (words (C.submatrix u v)) _ _ = _
  rw [hf,add_ok hp,← Matrix.submatrix_mul A B _ id _ Function.bijective_id]
  simp [words,u,v,index_block]

theorem read_seven (hp : p ≤ 2^b) (hd : 0 < d) (i : Fin a) (j : Fin c) :
    tile ha hc b p (square b p) (words A) (words B) (words C) (block hd i) (block hd j)
      (lane hd i) (lane hd j) = ((A*B+C) i j).val :=
  read_tile ha hc A B C hp hd _ (square_ok hp) i j

def gridColumns (a c d b work : ℕ) :=
  count a d * count c d * (work + d^2*(2*(b+1)))

theorem grid_bound {w K : ℝ} {work : ℕ} (hd : 0 < d)
    (h : ((work + d^2*(2*(b+1)) : ℕ) : ℝ) ≤ K*(d:ℝ)^w) :
    (gridColumns a c d b work : ℝ) ≤ TileController.price w (a,c,d)*K := by
  unfold gridColumns TileController.price tiled blocks
  rw [count_eq a hd,count_eq c hd,Nat.cast_mul,mul_assoc,mul_comm ((d:ℝ)^w)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem seven_bound {w : ℝ} (hw : 0 ≤ w) (h7 : 7 ≤ (2:ℝ)^w) (hd : 0 < d) :
    (gridColumns a c d b (columns b (Nat.clog 2 d)) : ℝ) ≤
      TileController.price w (a,c,d)*(7*2^w*price b) := by
  apply grid_bound hd
  have ht := Nat.add_le_add (columns_le b (Nat.clog 2 d))
    (Nat.mul_le_mul_left (d^2) (show 2*(b+1) ≤ price b by unfold price; omega))
  rw [← add_mul] at ht
  apply (Nat.cast_le.mpr ht).trans
  rw [Nat.cast_mul,mul_right_comm (7*2^w)]
  exact mul_le_mul_of_nonneg_right (rate hw h7 hd) (by positivity)

end DyadicRank.SevenWords
