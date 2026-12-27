import MathProofs.DyadicRank.JointDigit
import MathProofs.DyadicRank.ShiftWires

/-! Distribute the four inputs common to the local CRT updates.
An existing output can feed one consumer directly. Each additional
consumer costs one binary fork per bit. This counts the links to the
local arithmetic, excluding wiring within each arithmetic unit. -/
namespace DyadicRank.Radix.Joint
open PrimeTape.Shift (forkBit)

def branches (x : Bool) : (n : ℕ) → (Fin (n+1) → Bool) × ℕ
  | 0 => (fun _ => x,0)
  | n+1 =>
    let a := forkBit x
    let r := branches a.1.2 n
    (Fin.cons a.1.1 r.1,r.2+a.2)

theorem branches_spec (x : Bool) (n : ℕ) :
    branches x n = (fun _ => x,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [branches,forkBit,ih]
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Fin.cons_succ]

def copies (x : Bool) : (s : ℕ) → (Fin s → Bool) × ℕ
  | 0 => (fun _ => x,0)
  | n+1 => branches x n

theorem copies_spec (x : Bool) (s : ℕ) :
    copies x s = (fun _ => x,s-1) := by
  cases s with
  | zero => rfl
  | succ n => exact branches_spec x n

def lines (s w x : ℕ) : (Fin s → ℕ → Bool) × ℕ :=
  let bit := fun j => copies (x.testBit j) s
  (fun i j => if j < w then (bit j).1 i else false, ∑ j : Fin w, (bit j.val).2)

theorem lines_spec (s w x : ℕ) (hx : x < 2^w) :
    lines s w x = (fun _ => x.testBit,w*(s-1)) := by
  refine Prod.ext ?_ ?_
  · funext i j
    simp only [lines,copies_spec]
    split
    · rfl
    · rename_i h
      exact (Nat.testBit_lt_two_pow
        (hx.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))).symm
  · simp only [lines,copies_spec,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul]

def busWidth (b k : ℕ) := k+(b+1)+b+b

def distribute (b k s m q : ℕ) (c : Seed) :=
  let a := lines s k m
  let d := lines s (b+1) q
  let r := lines s b c.shift
  let u := lines s b c.inverse
  ((fun i => (a.1 i,d.1 i,r.1 i,u.1 i)),a.2+d.2+r.2+u.2)

/-- Deliver the old modulus, full prime (including a possible carry),
reduced radius and inverse to every local digit calculation. -/
theorem distribute_spec {q : ℕ} [hp : Fact q.Prime] (b k s B m : ℕ)
    (h : q ≤ 2^b) (hb : B < 2^k) (hm : m < 2^k) (hc : q.Coprime m) :
    distribute b k s m q (seed b k B m q) =
      (fun _ => (m.testBit,q.testBit,(B : ZMod q).val.testBit,
        ((m : ZMod q)⁻¹).val.testBit),busWidth b k * (s-1)) := by
  have hq : q < 2^(b+1) := by rw [pow_succ]; have := hp.out.pos; omega
  rw [seed_spec b k B m h hb hm hc]
  simp only [distribute,lines_spec s k m hm,lines_spec s (b+1) q hq,
    lines_spec s b _ ((B : ZMod q).val_lt.trans_le h),
    lines_spec s b _ (((m : ZMod q)⁻¹).val_lt.trans_le h),busWidth,Nat.add_mul]

def netFee (b k : ℕ) := commonFee b k - busWidth b k

theorem seed_covers_bus (b k : ℕ) (hk : 2*b+1 ≤ k) :
    busWidth b k < seedFee b k := by
  have h : 4*k ≤ 4*(b+1)*k :=
    Nat.mul_le_mul_right k (by omega)
  unfold busWidth seedFee
  omega

theorem netFee_spec (b k : ℕ) (hk : 2*b+1 ≤ k) :
    commonFee b k = netFee b k + busWidth b k ∧ productFee b k < netFee b k := by
  have h := seed_covers_bus b k hk
  unfold netFee commonFee
  constructor <;> omega

end DyadicRank.Radix.Joint
