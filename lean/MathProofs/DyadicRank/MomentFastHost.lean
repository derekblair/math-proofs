import MathProofs.DyadicRank.MomentFastSave
import MathProofs.DyadicRank.MomentFastProduct
import MathProofs.DyadicRank.MomentFastSpace

/-! A two-term bound for the complete host charge. The numerical
coefficients retain the word widths and logarithms of the dimensions. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
open MomentGrid (rankScale scale_pos)
variable {n r p : ℕ}

def hostRow (n A α e r M m : ℕ) :=
  let d := height n
  let a := ramWidth n d α
  let L := tapeWidth n d
  let B := MomentGrid.bits (side n) (WordSieve.bits n M m)
  saveRow n (word n e) r + productRow n A d + writerRow n a L d +
    reserveRow a L + fillRow B a d

def hostRows (n A α e r M m p : ℕ) :=
  e*r*entryRate n (word n e) + (n+1)*rankScale r p * hostRow n A α e r M m

theorem hostBudget_rows (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M m : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    hostBudget A α o N r M m ≤ hostRows n A α (Arena.entries N) r M m p := by
  let d := height n
  let a := ramWidth n d α
  let L := tapeWidth n d
  let B := MomentGrid.bits (side n) (WordSieve.bits n M m)
  have ht := Nat.le_mul_of_pos_right (n+1) (scale_pos hr hp)
  have hu := (product_rows n A d rfl).trans (Nat.mul_le_mul_right _ ht)
  have hv : reservationFee a L d ≤ (n+1)*rankScale r p * reserveRow a L :=
    (reservationFee_le n a L).trans (Nat.mul_le_mul_right _ ht)
  dsimp only [hostBudget]
  rw [depth_eq,length_eq]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (save_rows n (Arena.entries N) hr hp) hu)
    (writer_rows n a L d rfl hr hp)) hv) (fill_rows n B a d hr hp)).trans_eq ?_
  dsimp only [hostRows,hostRow,B,L,a,d]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
