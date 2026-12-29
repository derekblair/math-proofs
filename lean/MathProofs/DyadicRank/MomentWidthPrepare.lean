import MathProofs.DyadicRank.MomentWidthHost

/-! Host preparation through the allocation and fill of the workspace. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct Cache.Slots.Deferred Cache.Slots
open Arena Route
open MomentGrid (rankScale)

def hostPrice (h e s w j A α : ℕ) :=
  let a := address h α
  archive h e s + product h A + writer h a + reserveRow a (3*h) +
    fillRow (grid h (residue h w j)) a h

theorem host_bound (n A α e r M m : ℕ) :
    hostRow n A α e r M m ≤ hostPrice (bits n) (bits e) (bits r) (bits M) (bits m) A α := by
  have hd := height_digits n
  have ha : ramWidth n (height n) α ≤ address (bits n) α := ram_digits n α
  have ht := tape_digits n
  have hb := grid_digits (side_digits n) (residue_digits n M m)
  dsimp only [hostRow,hostPrice]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (archive_bound n e r) (product_bound n A)) (writer_bound n α)) ?_) ?_
  · unfold reserveRow transfer
    gcongr
  · unfold fillRow fillRate transfer
    gcongr

theorem preparation_bound {n r p : ℕ} (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M m : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    let e := Arena.entries N
    hostBudget A α o N r M m ≤
      e*r*incidence (bits n) (bits e) +
        (n+1)*rankScale r p * hostPrice (bits n) (bits e) (bits r) (bits M) (bits m) A α :=
  (hostBudget_rows A α o N M m hr hp).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (entry_digits n _))
      (Nat.mul_le_mul_left _ (host_bound n A α _ r M m)))

end DyadicRank.MomentWidth
