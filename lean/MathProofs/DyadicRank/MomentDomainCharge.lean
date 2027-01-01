import MathProofs.DyadicRank.MomentDomainOutput

/-! Separate the fixed fee from the local count. The same rates
apply with one header per occupied key and one mask per listed vertex. -/
noncomputable section
namespace DyadicRank.MomentDomain
open Batch (bits)
open MomentTwin (Plan common maskRate workRate fixed rate fixed_bound unit_bound)
open MomentTail (feed_add trial_bound)
open Sieve.Pinned
open Route (Input)
variable {n : ℕ}

theorem affine (P : Plan n) (N : Input n) (M p : ℕ) :
    let b := primeWidth (WordSieve.bound n M p)
    charge P N M p = common n M p + MomentTicket.volume P N * (maskRate (bits n) +
      Radix.requests (WordSieve.bound n M p)*workRate p b (regWidth n (p+2)) (stackWidth n (p+2))) := by
  have ha (a z : ℕ) : a+(z+1) = (a+1)+z := by omega
  dsimp only [charge,limit,cap,common]
  rw [ha (initFee _ _ _),feed_add]
  ring

theorem charge_bound (P : Plan n) (N : Input n) (M p : ℕ) :
    charge P N M p ≤ fixed n (bits n) (bits M) p + MomentTicket.volume P N*rate (bits n) (bits M) p := by
  rw [affine P N]
  exact Nat.add_le_add (fixed_bound n M p) (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul (trial_bound n M p) (unit_bound n M p)) _))

end DyadicRank.MomentDomain
