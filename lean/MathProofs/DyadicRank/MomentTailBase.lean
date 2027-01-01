import MathProofs.DyadicRank.MomentTailJoint
import MathProofs.DyadicRank.MomentTailRate

/-! Include the framed prime screen, mixed-radix sweep, register
initialization and dense write in the part independent of walks. -/
noncomputable section
namespace DyadicRank.MomentTail
open Batch (bits)
open Sieve.Pinned MomentWidth
open Cache.Slots.Deferred.Direct (pinEach sendFee outputBits)

def recoveryPrice (n h u p : ℕ) :=
  let b := residue h u (bits p)
  let t := trials h u p
  let k := accumulator h u (bits p) p
  (n+1)*screening h u (bits p) p +
    (t*startFee n h u p + sharedPrice b k t + (2+p)*n*(t*pointFee h u p + pinEach b k t))

theorem recovery_bound (n M p : ℕ) :
    let b := primeWidth (WordSieve.bound n M p)
    feedLimit PrimeTable.framedTree n M p (initFee n p b + (b+2+1)) (segmentPoint n p b M) ≤
      recoveryPrice n (bits n) (bits M) p :=
  Nat.add_le_add (framed_bound n M p)
    (joint_bound ((2+p)*n) (prime_digits n M p) (store_digits n M p) (trial_bound n M p)
      (start_bound n M p) (point_bound n M p))

def basePrice (n e h u p : ℕ) :=
  scanBase n e h + 3*coefficient p + (frames h p+2) + recoveryPrice n h u p + dense n p h u

theorem base_bound (n e M p : ℕ) :
    base PrimeTable.framedTree n e M p + sendFee (outputBits n M p+1) ((2+p)*n) ≤
      basePrice n e (bits n) (bits M) p := by
  have hs : scanBase n e (Route.height n) ≤ scanBase n e (bits n) := by
    have hd := height_digits n
    unfold scanBase
    gcongr
  have hc := Nat.add_le_add (Nat.add_le_add_right hs (3*coefficient p))
    (Nat.add_le_add_right (frame_digits n p) 2)
  exact Nat.add_le_add (Nat.add_le_add hc (recovery_bound n M p)) (dense_bound n M p)

end DyadicRank.MomentTail
