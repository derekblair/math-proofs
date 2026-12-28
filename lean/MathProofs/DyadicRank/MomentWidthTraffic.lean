import MathProofs.DyadicRank.MomentWidthHost

/-! Rounding address transfers up to groups of B+1 need not be
monotone in B. Drop the denominator before increasing the widths. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_le)
open Cache.Slots.Deferred.Direct Cache.Slots.Deferred Cache.Slots
open Arena Route Sparse
variable {b B a A w W : ℕ}

def bus (B A : ℕ) := 1+5*(1+(A+B))

theorem bus_bound (hb : b ≤ B) (ha : a ≤ A) : MomentGrid.factor b a ≤ bus B A :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.add_le_add_left
    ((Nat.div_le_self (a+b) (b+1)).trans (Nat.add_le_add ha hb)) 1)) 1

def checks (h : ℕ) := 4*(1+9+h+h)+8

theorem checks_bound (n : ℕ) : Shared.checkedRate n ≤ checks (bits n) := by
  have hn := le_refl (bits n)
  have hp := mul_digits (mul_digits (show bits 256 ≤ 9 from bits_le (by decide)) hn) hn
  have hu : Shared.pointer n ≤ 1+9+bits n+bits n :=
    (sum_digits (show bits 1 ≤ 1 from bits_le (by decide)) hp).trans (by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 hu) 8

def binaryPrice (h B W A : ℕ) := (h+1+h)*traffic W+transfer A B

theorem binary_bound (n : ℕ) (hb : b ≤ B) (hw : w ≤ W) (ha : a ≤ A) :
    binaryFee n b w a ≤ binaryPrice (bits n) B W A := by
  have hd := height_digits n
  unfold binaryFee binaryPrice traffic transfer
  gcongr

def cell (h B A : ℕ) := 3*h+transfer (3*h) (h+1)+4*(B+1)*(h+1)+transfer A B

theorem cell_bound (n : ℕ) (hb : b ≤ B) (ha : a ≤ A) :
    cellFee n b a (tapeWidth n (Nat.clog 2 n)) ≤ cell (bits n) B A := by
  have ht : tapeWidth n (Nat.clog 2 n) ≤ 3*bits n := tape_digits n
  have hl : Cache.bits (limit (Fin n)) ≤ bits n+1 := limit_digits n
  dsimp only [cellFee,cell,transfer]
  gcongr

end DyadicRank.MomentWidth
