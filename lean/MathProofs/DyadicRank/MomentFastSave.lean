import MathProofs.DyadicRank.MomentFastBank

/-! Separate the number of raw list entries, counting duplicates,
from the host order. Both terms use the arena's actual word width. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
open MomentGrid (rankScale scale_pos)
variable {r p : ℕ}

def routingEntry (n w : ℕ) := (height n+1)*rowFee n*traffic w

def routingRow (n w : ℕ) :=
  ((height n+1)*(rowFee n+(2*height n+1))+4)*traffic w

theorem routing_rows (n e w : ℕ) :
    Arena.setup n e * traffic w ≤ e*routingEntry n w + (n+1)*routingRow n w := by
  have hu := Nat.mul_le_mul_right (rowFee n) (Nat.add_le_add_right (Nat.le_succ n) e)
  have hv := Nat.mul_le_mul_right (2*height n+1) (Nat.le_succ n)
  have ht := Nat.mul_le_mul_left (height n+1) (Nat.add_le_add hu hv)
  refine (Nat.mul_le_mul_right (traffic w)
    (Nat.add_le_add ht (directory_bound_linear n))).trans_eq ?_
  unfold routingEntry routingRow
  rw [Nat.succ_eq_add_one]
  ring

def entryRate (n w : ℕ) := routingEntry n w + arcRate n w 1

def saveRow (n w r : ℕ) := routingRow n w + bankRow n + treeRow n w r

theorem save_rows (n e : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    let w := word n e
    saveFee n e r ≤ e*r*entryRate n w + (n+1)*rankScale r p * saveRow n w r := by
  intro w
  have he := Nat.mul_le_mul_right (routingEntry n w) (Nat.le_mul_of_pos_right e hr)
  have ht := Nat.le_mul_of_pos_right (n+1) (scale_pos hr hp)
  have hu := (routing_rows n e w).trans
    (Nat.add_le_add he (Nat.mul_le_mul_right _ ht))
  have hb := (bank_rows n).trans (Nat.mul_le_mul_right _ ht)
  refine (Nat.add_le_add (Nat.add_le_add hu hb) (tree_rows n w e hr hp)).trans_eq ?_
  unfold entryRate saveRow
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
