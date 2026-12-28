import MathProofs.DyadicRank.MomentWidthTraffic

/-! Reopening the retained host at one screened prime. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct Cache.Slots.Deferred Cache.Slots
open Arena (traffic)
open Route (height)
variable {b B a A w W : ℕ}

def fixedSlice (h B A : ℕ) :=
  2*checks h+(2*B+1)*SevenWords.price B*bus B (A+checks h)+2*transfer A (3*h)

theorem constant_bound (n : ℕ) (hb : b ≤ B) (ha : a ≤ A) :
    constantFee n b a (tapeWidth n (Nat.clog 2 n)) ≤ fixedSlice (bits n) B A := by
  have ht : tapeWidth n (Nat.clog 2 n) ≤ 3*bits n := tape_digits n
  have hc := checks_bound n
  have hf := bus_bound hb (Nat.add_le_add ha hc)
  dsimp only [constantFee,fixedSlice,fixedWork,Quadrants.work,SevenWords.price,Bits.productCost,transfer]
  gcongr

def fixedPrice (h B W A : ℕ) :=
  setup h B + binaryPrice h B W A + h*transfer A h + 4*(fixedSlice h B A+traffic W)+2

theorem fixed_bound (n : ℕ) (hb : b ≤ B) (hw : w ≤ W) (ha : a ≤ A) :
    liveFixed n b w a ≤ fixedPrice (bits n) B W A := by
  have hd := height_digits n
  have hl := clog_digits n
  have hs := setup_bound (le_refl (bits n)) hb
  have hc := constant_bound n hb ha
  have ht := binary_bound n hb hw ha
  dsimp only [liveFixed,fixedPrice,transfer,traffic]
  gcongr

def linear (h B W A : ℕ) := h*(cell h B A+binaryPrice h B W A)

theorem linear_bound (n : ℕ) (hb : b ≤ B) (hw : w ≤ W) (ha : a ≤ A) :
    liveLinear n b w a ≤ linear (bits n) B W A :=
  Nat.mul_le_mul (clog_digits n) (Nat.add_le_add (cell_bound n hb ha)
    (binary_bound n hb hw ha))

def multiply (h B A : ℕ) :=
  h*(4*(8*B+148000)*SevenWords.price B*bus B (A+checks h))

theorem multiply_bound (n : ℕ) (hb : b ≤ B) (ha : a ≤ A) :
    productUnit n b a ≤ multiply (bits n) B A := by
  have hd := clog_digits n
  have hf := bus_bound hb (Nat.add_le_add ha (checks_bound n))
  unfold productUnit multiply SevenWords.price Bits.productCost
  gcongr

end DyadicRank.MomentWidth
