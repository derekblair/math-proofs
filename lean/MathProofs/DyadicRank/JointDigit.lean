import MathProofs.DyadicRank.RadixStep

/-! Separate the two reductions and the reciprocal that are invariant
across a round from the arithmetic specific to one signed target. -/
namespace DyadicRank.Radix.Joint
open Bits WordSieve

structure Seed where
  shift : ℕ
  inverse : ℕ
  columns : ℕ

def seed (b k B m q : ℕ) : Seed :=
  let a := reduceNat b q k B
  let r := reduceNat b q k m
  let u := reciprocal b q r.1
  ⟨a.1,u.1,a.2+r.2+u.2⟩

def localDigit (b k q : ℕ) (c : Seed) (x y : ℕ) :=
  let z := reduceNat b q k x
  let v := plus b q y c.shift
  let d := subtract b q v.1 z.1
  let t := times b q d.1 b c.inverse
  (t.1,z.2+v.2+d.2+t.2)

def seedFee (b k : ℕ) := 4*(b+1)*k + 4*(b+1)*k + 2*b*productCost b
def productFee (b k : ℕ) := 2*k*(b+1)
def commonFee (b k : ℕ) := seedFee b k + productFee b k
def valueFee (b k : ℕ) :=
  4*(b+1)*k + 2*addCost b + 2*productCost b + 2*k*b + k

theorem seed_spec {q : ℕ} [hp : Fact q.Prime] (b k B m : ℕ)
    (h : q ≤ 2^b) (hb : B < 2^k) (hm : m < 2^k) (hc : q.Coprime m) :
    seed b k B m q = ⟨(B : ZMod q).val,((m : ZMod q)⁻¹).val,seedFee b k⟩ := by
  have hn : (m : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).mp hc
  simp only [seed,reduceNat_spec b h _ _ hb,reduceNat_spec b h _ _ hm,
    reciprocal_spec b h _ hn,seedFee]

/-- The scalar digit is recovered exactly, including its full column
count. This identity does not need any word or coprimality hypotheses. -/
theorem digit_split (b k B m x q y : ℕ) :
    let c := seed b k B m q
    let d := localDigit b k q c x y
    digit b k B m x q y = (d.1,d.2+c.columns) := by
  refine Prod.ext rfl ?_
  simp only [digit,localDigit,seed]
  ac_rfl

theorem split_fee (b k : ℕ) : Radix.fee b k = valueFee b k + commonFee b k := by
  unfold Radix.fee digitCost valueFee commonFee productFee seedFee
  ring

end DyadicRank.Radix.Joint
