import MathProofs.DyadicRank.MomentTailRows
import MathProofs.DyadicRank.MomentTailRemainder

/-! Bounds on the same positive-arity template run. For the
rank-shaped estimate the only extra term is the number of walks
above the pooled allowance times their digit-length price. -/
noncomputable section
namespace DyadicRank.MomentTail
open Batch (bits)
open Cache.Slots.Deferred.Direct (sendFee outputBits)
open Route (Input)
open Sieve.Pinned
variable {n p r : ℕ}

def charge (N : Input n) (M p : ℕ) :=
  templateLimit PrimeTable.framedTree N M p + sendFee (outputBits n M p+1) ((2+p)*n)

theorem charge_bound (N : Input n) (M : ℕ) (hp : 0 < p) :
    charge N M p ≤ basePrice n (Arena.entries N) (bits n) (bits M) p +
      walks N * walkPrice (bits n) (bits M) p := by
  have h := templateLimit_degree PrimeTable.framedTree N M hp
  rw [template_affine _ N M hp] at h
  refine (Nat.add_le_add_right h (sendFee (outputBits n M p+1) ((2+p)*n))).trans ?_
  rw [Nat.add_right_comm]
  exact Nat.add_le_add (base_bound n _ M p) (Nat.mul_le_mul_left _ (perWalk_bound n M p))

theorem charge_tail (N : Input n) (M : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    charge N M p ≤ rankPrice n (Arena.entries N) (bits n) (bits M) r p +
      overrun N r p * walkPrice (bits n) (bits M) p := by
  have hw : walks N ≤ window n (Arena.entries N) r p + overrun N r p := by
    unfold overrun
    omega
  exact (charge_bound N M (by omega : 0 < p)).trans (rank_bound _ _ _ _ hr hp hw)

theorem charge_rank (N : Input n) (M : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hw : walks N ≤ window n (Arena.entries N) r p) :
    charge N M p ≤ rankPrice n (Arena.entries N) (bits n) (bits M) r p := by
  have h := charge_tail N M hr hp
  rw [(overrun_iff N r p).mpr hw,Nat.zero_mul,Nat.add_zero] at h
  exact h

end DyadicRank.MomentTail
