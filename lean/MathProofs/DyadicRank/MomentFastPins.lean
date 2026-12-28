import MathProofs.DyadicRank.MomentFastBudget
import MathProofs.DyadicRank.MomentScalePins

/-! One host, screen and opening stream for all retained pins. Keep
the exact joint transport charge at the actual request count. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
open MomentGrid (rankScale scale_pos)
variable {n r p : ℕ}

def pinsFast (n A α e r M p s : ℕ) :=
  let w := word n e
  let a := ramWidth n (height n) α
  let b := WordSieve.bits n M p
  let t := Radix.requests (WordSieve.bound n M p)
  let O := openingRow n b w a
  let C := inputTraffic 1 b M p a + MomentGrid.injectRow n (height n) b M α p
  let S := screenRow n (height n * perRow (Fin n)) (WordSieve.rounds n M p)
  e*r*entryRate n w + (n+1)*rankScale r p * (hostRow n A α e r M p + S + t*(O+s*C)) +
    Radix.Joint.limit b (WordSieve.wide n M p) t 0 0 s

set_option maxHeartbeats 800000 in
theorem pinsRankLimit_rows (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M s : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    pinsRankLimit PrimeTable.framedTree A α o N r M p s ≤
      pinsFast n A α (Arena.entries N) r M p s := by
  let b := WordSieve.bits n M p
  let w := word n (Arena.entries N)
  let a := ramWidth n (depth o) α
  let t := Radix.requests (WordSieve.bound n M p)
  let k := WordSieve.wide n M p
  have hs := (boards_screen_rows o N M p).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (n+1) (scale_pos hr hp)))
  have hd : depth o = Nat.clog 2 n := depth_eq o
  have hc := Nat.mul_le_mul_left t (Nat.mul_le_mul_left (rankScale r p)
    (Nat.add_le_add (traffic_rows n b M p a) (MomentGrid.inject_rows n (depth o) b M α p hd)))
  have ho : openUnit n b w a ≤ (n+1)*openingRow n b w a := le_rfl
  have hu := Nat.mul_le_mul_left t (Nat.mul_le_mul_left (rankScale r p) ho)
  have hv := Nat.add_le_add (Nat.add_le_add_right hu (t*Radix.Joint.commonFee b k))
    (Nat.mul_le_mul_left s (Nat.add_le_add_right hc (t*Radix.Joint.valueFee b k+k)))
  refine (Nat.add_le_add (Nat.add_le_add (hostBudget_rows A α o N M p hr hp) hs)
    (Nat.add_le_add_right hv (Radix.Joint.delivery b k t s))).trans_eq ?_
  dsimp only [hostRows,pinsFast,Radix.Joint.limit,a,b,k,t,w]
  rw [depth_eq]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
