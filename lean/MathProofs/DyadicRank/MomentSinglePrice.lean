import MathProofs.DyadicRank.MomentSingleOutput
import MathProofs.DyadicRank.MomentTailBase

/-! Replace the addresses, prime widths and number of trials by bounds
in digit lengths. A supplied upper bound on the digits of L suffices. -/
noncomputable section
namespace DyadicRank.MomentSingle
open Batch (bits)
open Cache.Slots (transfer)
open Cache.Slots.Deferred.Direct (pinEach)
open Sieve.Pinned Tape.Ram
open MomentTail (prime_digits trial_bound store_digits framed_bound joint_bound)
open MomentWidth (clog_digits sum_digits succ_digits residue accumulator trials screening
  sharedPrice dense dense_bound)
variable {b a d B A D : ℕ}

def registerDigits (h d p : ℕ) := bits (2+p)+h+(d+1)

theorem width_digits (n L p : ℕ) (hd : bits L ≤ d) :
    width n L p ≤ registerDigits (bits n) d p := by
  rw [width_eq]
  exact (clog_digits _).trans (sum_digits (Batch.bits_mul (2+p) n)
    ((succ_digits L).trans (Nat.succ_le_succ hd)))

theorem opening_mono (L : ℕ) (hb : b ≤ B) (ha : a ≤ A) (hd : d ≤ D) :
    opening L b a d ≤ opening L B A D := by
  unfold opening initRate framePort frameBits transfer
  gcongr

theorem setup_mono (n L p : ℕ) (hb : b ≤ B) (ha : a ≤ A) (hd : d ≤ D) :
    setup n L p b a d ≤ setup n L p B A D := by
  unfold setup body
  rw [deliveredRate_eq,deliveredRate_eq]
  unfold boundary Tape.Words.price Bits.productCost framePort frameBits transfer
  gcongr

theorem coordinateFee_mono (u : ℕ) (hb : b ≤ B) (ha : a ≤ A) :
    coordinateFee b a u ≤ coordinateFee B A u := by
  unfold coordinateFee Bits.productCost transfer
  gcongr

def price (n L h d u p : ℕ) :=
  let b := residue h u (bits p)
  let a := registerDigits h d p
  let t := trials h u p
  let k := accumulator h u (bits p) p
  opening L b a (d+1) + ((n+1)*screening h u (bits p) p +
    (t*setup n L p b a (d+1) + sharedPrice b k t +
      (2+p)*n*(t*coordinateFee b a u + pinEach b k t))) + dense n p h u

set_option maxHeartbeats 800000 in
theorem charge_bound (n L M p : ℕ) (hd : bits L ≤ d) :
    charge n L M p ≤ price n L (bits n) d (bits M) p := by
  have hb := prime_digits n M p
  have ha := width_digits n L p hd
  have hc := (succ_digits L).trans (Nat.succ_le_succ hd)
  exact Nat.add_le_add (Nat.add_le_add (opening_mono L hb ha hc)
    (Nat.add_le_add (framed_bound n M p)
      (joint_bound ((2+p)*n) hb (store_digits n M p) (trial_bound n M p)
        (setup_mono n L p hb ha hc) (coordinateFee_mono (bits M) hb ha))))
    (dense_bound n M p)

end DyadicRank.MomentSingle
