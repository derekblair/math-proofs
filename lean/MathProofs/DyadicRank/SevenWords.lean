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

end DyadicRank.SevenWords
