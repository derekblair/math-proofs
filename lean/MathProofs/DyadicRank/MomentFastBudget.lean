import MathProofs.DyadicRank.MomentFastRepeat
import MathProofs.DyadicRank.MomentFastScreen

/-! All terms of the returned charge with the framed screen. Only
the numerical sizes of the host, input lists and pattern are needed. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
open MomentGrid (rankScale scale_pos)
variable {n r p : ℕ}

def finalFee (n M m : ℕ) :=
  let t := WordSieve.rounds n M m
  let b := WordSieve.bits n M m
  let k := WordSieve.wide n M m
  t*Radix.fee b k + k + Radix.PrimeTape.fee b t

def fastBudget (n A α e r M m p u : ℕ) :=
  let w := word n e
  let a := ramWidth n (height n) α
  let b := WordSieve.bits n M m
  let t := WordSieve.rounds n M m
  e*r*entryRate n w + (n+1)*rankScale r p * (hostRow n A α e r M m +
    t*primeRow n b w a M m u + screenRow n (height n*perRow (Fin n)) t) +
    finalFee n M m

set_option maxHeartbeats 800000 in
theorem rankBudget_rows (A α : ℕ) (o : Order (Fin n)) (N : Input n) (M m : ℕ)
    (hr : 1 ≤ r) (hp : 3 ≤ p) {c u : ℕ} (hc : c ≤ (n+1)*u) :
    rankBudget PrimeTable.framedTree A α o N r M m p c ≤
      fastBudget n A α (Arena.entries N) r M m p u := by
  let b := WordSieve.bits n M m
  let w := word n (Arena.entries N)
  let a := ramWidth n (height n) α
  have ht := WordSieve.rounds_le n M m
  have hs := (boards_screen_rows o N M m).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (n+1) (scale_pos hr hp)))
  have hk := Nat.add_le_add_right (Nat.mul_le_mul_right
    (Radix.fee b (WordSieve.wide n M m)) ht) (WordSieve.wide n M m)
  have hu := repeat_rows n b w a r M m p hc
  have hd : ramWidth n (depth o) α = a := by unfold a; rw [depth_eq]
  dsimp only [rankBudget]
  rw [hd]
  refine (Nat.add_le_add (hostBudget_rows A α o N M m hr hp)
    (Nat.add_le_add (Nat.add_le_add hu (Nat.add_le_add hk hs)) (tape_mono b ht))).trans_eq ?_
  dsimp only [fastBudget,hostRows,finalFee,a,b,w]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
