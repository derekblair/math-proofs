import MathProofs.DyadicRank.MomentFastPanel
import MathProofs.DyadicRank.DirectStream

/-! The checked count writer, reservation and workspace initialization
are one-time costs. Retain the extra word even at host order zero. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
open MomentGrid (rankScale scale_pos)
variable {r p : ℕ}

def writerRow (n α L d : ℕ) :=
  d*copyRate α L (bits (limit (Fin n))) + 4*(L+1) + 4*(4*transfer α L + L)

theorem writer_rows (n α L d : ℕ) (hd : d = Nat.clog 2 n) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    writerFee n α L d (d*n*r) ≤ (n+1)*rankScale r p * writerRow n α L d := by
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left d (Nat.le_succ n)) (rank_le_scale hr hp)
  have ha := Nat.mul_le_mul_right (copyRate α L (bits (limit (Fin n)))) ht
  have hg : directoryFee d ≤ 4*(n+1)*rankScale r p := by
    rw [hd]
    exact (directory_bound_linear n).trans (Nat.le_mul_of_pos_right _ (scale_pos hr hp))
  refine (Nat.add_le_add (Nat.add_le_add ha (Nat.mul_le_mul_right (L+1) hg))
    (Nat.mul_le_mul_right (4*transfer α L + L) hg)).trans_eq ?_
  unfold writerRow
  rw [Nat.succ_eq_add_one]
  ring

def reserveRow (α L : ℕ) := 8*(L+1)+α+transfer α α

def fillRow (B α d : ℕ) := transfer α α + (d+257)*fillRate B α + (α+1)

theorem fill_rows (n B α d : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    fillFee B α (d*n*r+Shared.capacity n r) ≤ (n+1)*rankScale r p * fillRow B α d := by
  let q := (n+1)*rankScale r p
  have hq : 1 ≤ q := Nat.mul_pos (Nat.succ_pos n) (scale_pos hr hp)
  have hm : n*r ≤ q := Nat.mul_le_mul (Nat.le_succ n) (rank_le_scale hr hp)
  have ht : d*n*r+Shared.capacity n r ≤ d*q+(q+256*q) := by
    unfold Shared.capacity
    rw [mul_assoc d n r,mul_assoc 256 n r]
    exact Nat.add_le_add (Nat.mul_le_mul_left d hm)
      (Nat.add_le_add hq (Nat.mul_le_mul_left 256 hm))
  refine (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left (transfer α α) hq)
    (Nat.mul_le_mul_right (fillRate B α) ht)) (Nat.le_mul_of_pos_left (α+1) hq)).trans_eq ?_
  dsimp only [fillRow,q]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
