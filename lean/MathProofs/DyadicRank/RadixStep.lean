import MathProofs.DyadicRank.Wide
import MathProofs.DyadicRank.WordSum

/-! A mixed-radix CRT step. The current residue x lies in [0,m).
Use a new prime q to find the unique digit t in [0,q) for which
x + m t represents the requested shifted residue. -/
namespace DyadicRank.Radix
open Bits WordSieve
variable {q : ℕ} [hq : Fact q.Prime]

def reduceNat (b q k x : ℕ) := times b q 1 k x

theorem reduceNat_spec (b : ℕ) (h : q ≤ 2^b) (k x : ℕ) (hx : x < 2^k) :
    reduceNat b q k x = ((x : ZMod q).val,4*(b+1)*k) := by
  have ht := times_aux b h 1 k x hx
  rw [ZMod.val_one'' hq.out.ne_one,one_mul] at ht
  exact ht

def digit (b k B m x q y : ℕ) :=
  let a := reduceNat b q k B
  let r := reduceNat b q k m
  let z := reduceNat b q k x
  let v := plus b q y a.1
  let d := subtract b q v.1 z.1
  let u := reciprocal b q r.1
  let t := times b q d.1 b u.1
  (t.1,a.2+r.2+z.2+v.2+d.2+u.2+t.2)

def digitCost (b k : ℕ) := 3*(4*(b+1)*k)+2*addCost b+(2*b+2)*productCost b

def correction (B m x : ℕ) (y : ZMod q) := (y+B-x)*(m:ZMod q)⁻¹

theorem digit_spec (b k B m x : ℕ) (y : ZMod q) (h : q ≤ 2^b)
    (hb : B < 2^k) (hm : m < 2^k) (hx : x < m) (hc : q.Coprime m) :
    digit b k B m x q y.val = ((correction B m x y).val,digitCost b k) := by
  have hn : (m : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hq.out).mp hc
  simp only [digit,reduceNat_spec b h _ _ hb,reduceNat_spec b h _ _ hm,
    reduceNat_spec b h _ _ (hx.trans hm),plus_spec b h,subtract_spec b h,
    reciprocal_spec b h _ hn,times_spec b h,correction,digitCost,addCost,productCost]
  congr 1
  ring

theorem corrected (B m x : ℕ) (y : ZMod q) (hc : q.Coprime m) :
    ((x + m*(correction B m x y).val : ℕ) : ZMod q) = y+B := by
  have hn : (m : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hq.out).mp hc
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,correction,
    mul_comm (m:ZMod q),mul_assoc,inv_mul_cancel₀ hn,mul_one]
  ring

structure State where
  modulus : ℕ
  value : ℕ
  columns : ℕ

def step (b k B q y : ℕ) (s : State) :=
  let t := digit b k B s.modulus s.value q y
  let a := Wide.multiply k s.modulus b t.1
  let r := adc k s.value a.1 0
  let m := Wide.multiply k s.modulus (b+1) q
  State.mk m.1 r.1 (s.columns+t.2+a.2+r.2+m.2)

def fee (b k : ℕ) := digitCost b k + 2*k*b + k + 2*k*(b+1)

theorem step_spec (b k B : ℕ) (s : State) (y : ZMod q) (h : q ≤ 2^b)
    (hb : B < 2^k) (hm : s.modulus*q < 2^k) (hx : s.value < s.modulus)
    (hc : q.Coprime s.modulus) :
    step b k B q y.val s = ⟨s.modulus*q,
      s.value+s.modulus*(correction B s.modulus s.value y).val,s.columns+fee b k⟩ := by
  have hm' := (Nat.le_mul_of_pos_right s.modulus hq.out.pos).trans_lt hm
  have ht : s.modulus*(correction B s.modulus s.value y).val < 2^k :=
    (Nat.mul_le_mul_left _ (correction B s.modulus s.value y).val_lt.le).trans_lt hm
  have he : q < 2^(b+1) := by rw [pow_succ]; have := hq.out.pos; omega
  simp only [step,digit_spec b k B _ _ y h hb hm' hx hc,
    Wide.multiply_spec _ _ _ _ hm' ((correction B s.modulus s.value y).val_lt.trans_le h) ht,
    adc_spec k _ _ 0 (hx.trans hm') ht (by decide), Nat.add_zero,
    Wide.multiply_spec _ _ _ _ hm' he hm,fee]
  congr 1
  ring

end DyadicRank.Radix
