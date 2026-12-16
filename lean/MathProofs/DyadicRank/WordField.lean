import MathProofs.DyadicRank.Bits
import Mathlib.FieldTheory.Finite.Basic

/-! A word implementation of prime-field arithmetic. All value
calculations below operate on natural words with the explicit ripple
adder. Costs are full-adder columns, excluding selection and data access. -/
namespace DyadicRank.Bits
variable {p : ℕ} [hp : Fact p.Prime]

def productCost (b : ℕ) := 4*(b+1)*b

def power (b p x : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | k+1, y =>
    let a := power b p x k (y/2)
    let c := times b p a.1 b a.1
    let d := times b p c.1 b (if y%2 = 0 then 1 else x)
    (d.1, a.2+c.2+d.2)

theorem power_spec (b : ℕ) (h : p ≤ 2^b) (x : ZMod p) (k y : ℕ) (hy : y < 2^k) :
    power b p x.val k y = ((x^y).val, 2*k*productCost b) := by
  have h₁ : (1 : ZMod p).val = 1 := ZMod.val_one'' hp.out.ne_one
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at hy
    simp [power, show y = 0 by omega, h₁]
  | succ k ih =>
    rw [pow_succ] at hy
    have he : (if y%2 = 0 then 1 else x.val) = (x^(y%2)).val := by
      by_cases e : y%2 = 0
      · simp [e, h₁]
      · simp [show y%2 = 1 by omega]
    have hf : x^(y/2)*x^(y/2)*x^(y%2) = x^y := by
      rw [← pow_add, ← pow_add, show y/2+y/2+y%2 = y by omega]
    simp only [power, ih (y/2) (by omega), he, times_spec b h, hf]
    unfold productCost
    congr 1
    ring

def reciprocal (b p x : ℕ) := power b p x b (p-2)

theorem reciprocal_spec (b : ℕ) (h : p ≤ 2^b) (x : ZMod p) (hx : x ≠ 0) :
    reciprocal b p x.val = ((x⁻¹).val, 2*b*productCost b) := by
  have h₂ := hp.out.two_le
  have he : x^(p-2) = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show p-2+1 = p-1 by omega, ZMod.pow_card_sub_one_eq_one hx]
  rw [reciprocal, power_spec b h x _ _ (by omega), he]

theorem neg_one_word : (-1 : ZMod p).val = p-1 := by
  cases p with
  | zero => exact (Nat.not_prime_zero hp.out).elim
  | succ p => exact ZMod.val_neg_one p

def reduce (b p k : ℕ) (z : ℤ) :=
  times b p (if z < 0 then p-1 else 1) k z.natAbs

theorem reduce_spec (b : ℕ) (h : p ≤ 2^b) (k : ℕ) (z : ℤ) (hz : z.natAbs < 2^k) :
    reduce b p k z = ((z : ZMod p).val, 4*(b+1)*k) := by
  have h₁ : (1 : ZMod p).val = 1 := ZMod.val_one'' hp.out.ne_one
  unfold reduce
  split
  next hn =>
    rw [← neg_one_word (p := p), times_aux b h _ _ _ hz]
    have he : (z.natAbs : ℤ) = -z := by omega
    have e : (z.natAbs : ZMod p) = -(z : ZMod p) := by simpa using congrArg (fun z : ℤ => (z : ZMod p)) he
    rw [e, neg_mul_neg, one_mul]
  next hn =>
    rw [← h₁, times_aux b h _ _ _ hz, one_mul]
    have he : (z.natAbs : ℤ) = z := by omega
    have e : (z.natAbs : ZMod p) = (z : ZMod p) := by simpa using congrArg (fun z : ℤ => (z : ZMod p)) he
    rw [e, h₁]

/-- Update a cell using the already computed inverse pivot scaled
by minus one. Each of the three factors is a canonical residue. -/
def cell (b p a c r q : ℕ) :=
  let u := times b p c b r
  let v := times b p u.1 b q
  let w := plus b p a v.1
  (w.1, u.2 + v.2 + w.2)

def cellCost (b : ℕ) := 2*productCost b + 2*(b+1)

theorem cell_spec (b : ℕ) (h : p ≤ 2^b) (a c r q : ZMod p) :
    cell b p a.val c.val r.val q.val = ((a+c*r*q).val, cellCost b) := by
  simp only [cell, times_spec b h, plus_spec b h, cellCost, productCost]
  congr 1
  ring

end DyadicRank.Bits
