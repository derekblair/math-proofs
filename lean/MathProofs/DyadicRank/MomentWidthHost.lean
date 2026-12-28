import MathProofs.DyadicRank.MomentWidthSave
import MathProofs.DyadicRank.MomentWidthTable

/-! A bound for the entire per-row host coefficient.
It is polynomial in the five lengths and the two address parameters. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_le bits_mono)
open Cache.Slots.Deferred.Direct Cache.Slots.Deferred Cache.Slots
open Arena Route Sparse

def product (h A : ℕ) :=
  let u := h*h+6
  3*h*(5200*u*(3*h+4+2)^2)+((4*h+1)*u+A*20)+4

theorem weight_bound (n : ℕ) : weightRow n (height n) ≤ bits n*bits n+6 :=
  Nat.add_le_add_right (Nat.mul_le_mul (height_digits n) (limit_log n)) 6

theorem weight_digits (n : ℕ) : Nat.clog 2 (panelWeight n (height n) n) ≤ 3*bits n+4 := by
  have hl := mul_digits (value_digits (height_digits n)) (value_digits (limit_log n))
  have hw := sum_digits hl (show bits 6 ≤ 3 from bits_le (by decide))
  refine (clog_digits _).trans ((bits_mono (weight_rows n (height n) rfl)).trans
    ((mul_digits (succ_digits n) hw).trans ?_))
  omega

theorem product_bound (n A : ℕ) : productRow n A (height n) ≤ product (bits n) A := by
  have hd := height_digits n
  have hw := weight_bound n
  have hb := weight_digits n
  dsimp only [productRow,product]
  gcongr

def address (h α : ℕ) := max α (9+3*h)

def writer (h a : ℕ) :=
  let l := 3*h
  h*copyRate a l (h+1)+4*(l+1)+4*(4*transfer a l+l)

theorem writer_bound (n α : ℕ) :
    writerRow n (ramWidth n (height n) α) (tapeWidth n (height n)) (height n) ≤
      writer (bits n) (address (bits n) α) := by
  have hd := height_digits n
  have ht := tape_digits n
  have ha := ram_digits n α
  have hl : Cache.bits (limit (Fin n)) ≤ bits n+1 := limit_digits n
  dsimp only [writerRow,writer,address,copyRate,transfer]
  gcongr

end DyadicRank.MomentWidth
