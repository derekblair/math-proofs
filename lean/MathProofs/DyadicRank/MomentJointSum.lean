import MathProofs.DyadicRank.Bits
import MathProofs.DyadicRank.SignedArray

/-! Add two biased words, retaining the carry. A second adder
subtracts one copy of the bias by complement and carry-in. The
low output field is exact whenever the signed result fits. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Arena (Word narrow narrow_ok)
open Cache (readInt)
variable {b : ℕ}

def sumWord (x y : Word (b+1)) :=
  let a := Bits.adc (b+1) x.val y.val 0
  let t := Bits.adc (b+2) a.1 (2^(b+2)-1-2^b) 1
  (narrow (b+1) (t.1-2^(b+2)),a.2+t.2)

theorem sumWord_eq (x y : Word (b+1)) :
    sumWord x y = (narrow (b+1) (x.val+y.val-2^b),(b+1)+(b+2)) := by
  have hx := x.isLt
  have hy := y.isLt
  have hu : 2^(b+1) = 2^b * 2 := pow_succ _ _
  have hv : 2^(b+2) = 2^(b+1) * 2 := pow_succ _ _
  have hs := Bits.adc_spec (b+1) _ _ 0 hx hy (by decide)
  have ht := Bits.adc_spec (b+2) (x.val+y.val) (2^(b+2)-1-2^b) 1
    (by omega) (by omega) (by decide)
  have he : x.val+y.val+(2^(b+2)-1-2^b)+1-2^(b+2) = x.val+y.val-2^b := by omega
  simp only [sumWord,hs,Nat.add_zero,ht,he]

theorem sum_columns (x y : Word (b+1)) : (sumWord x y).2 = (b+1)+(b+2) :=
  congrArg Prod.snd (sumWord_eq x y)

theorem read_sum (x y : Word (b+1)) (h : |readInt x + readInt y| < ((2^b : ℕ) : ℤ)) :
    readInt (sumWord x y).1 = readInt x + readInt y := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  unfold readInt at hl hr
  have hu : 2^(b+1) = 2^b * 2 := pow_succ _ _
  have he : x.val+y.val-2^b < 2^(b+1) := by omega
  simp only [sumWord_eq,readInt,narrow_ok _ _ he]
  omega

end DyadicRank.MomentJoint
