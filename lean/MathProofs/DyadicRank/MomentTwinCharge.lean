import MathProofs.DyadicRank.MomentTwinRate

/-! One-time and linear costs include opening the frame bank, screening,
recovery and the dense copy. Only the last term scales with the number
of pairs of labels. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache.Slots.Deferred.Direct (pinEach sendFee outputBits)
open MomentTail MomentWidth Sieve.Pinned
variable {n : ℕ}

def fixed (n h u p : ℕ) :=
  let b := residue h u (bits p)
  let t := trials h u p
  let k := accumulator h u (bits p) p
  loadPrice n h u p + ((n+1)*screening h u (bits p) p +
    (t*filePrice n h u p + sharedPrice b k t + (2+p)*n*(t*scalePrice h u p + pinEach b k t)))
    + dense n p h u

def rate (h u p : ℕ) := maskRate h + trials h u p*unitPrice h u p

def common (n M p : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  opening n p b + feedLimit PrimeTable.framedTree n M p
    (initFee n (p+2) b+1) (segmentPoint n (p+2) b M) + sendFee (outputBits n M p+1) ((2+p)*n)

theorem fixed_bound (n M p : ℕ) : common n M p ≤ fixed n (bits n) (bits M) p :=
  Nat.add_le_add (Nat.add_le_add (load_bound n M p) (Nat.add_le_add (framed_bound n M p)
    (joint_bound ((2+p)*n) (prime_digits n M p) (store_digits n M p) (trial_bound n M p)
      (file_bound n M p) (scale_bound n M p)))) (dense_bound n M p)

theorem Plan.affine (P : Plan n) (M p : ℕ) :
    let b := primeWidth (WordSieve.bound n M p)
    P.charge M p = common n M p + P.volume * (maskRate (bits n) +
      Radix.requests (WordSieve.bound n M p)*workRate p b (regWidth n (p+2)) (stackWidth n (p+2))) := by
  have ha (a z : ℕ) : a+(z+1) = (a+1)+z := by omega
  dsimp only [Plan.charge,Plan.limit,Plan.cap,common]
  rw [ha (initFee _ _ _),feed_add]
  ring

theorem Plan.charge_bound (P : Plan n) (M p : ℕ) :
    P.charge M p ≤ fixed n (bits n) (bits M) p + P.volume*rate (bits n) (bits M) p := by
  rw [P.affine]
  exact Nat.add_le_add (fixed_bound n M p) (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul (trial_bound n M p) (unit_bound n M p)) _))

end DyadicRank.MomentTwin
