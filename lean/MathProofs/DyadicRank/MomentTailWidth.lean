import MathProofs.DyadicRank.MomentTailAffine
import MathProofs.DyadicRank.MomentWidthSurvey

/-! The division-free sweep excludes no primes. Its order, register,
frame and prime sizes have the same binary-length parameters as the
blocked solver, with no rank or external address parameter. -/
noncomputable section
namespace DyadicRank.MomentTail
open Batch (bits)
open Sieve.Pinned MomentWidth
open Cache.Slots.Deferred.Direct

def registers (h p : ℕ) := bits (2+p)+h+bits (3*p+2)
def frames (h p : ℕ) := h+1+bits (coefficient p)

theorem register_digits (n p : ℕ) : regWidth n p ≤ registers (bits n) p :=
  (clog_digits (cells n p)).trans
    (sum_digits (Batch.bits_mul (2+p) n) (le_refl (bits (3*p+2))))

theorem frame_digits (n p : ℕ) : stackWidth n p ≤ frames (bits n) p :=
  mul_digits (succ_digits n) (le_refl (bits (coefficient p)))

theorem no_exclusions (n : ℕ) : Nat.clog 2 1 ≤ loss n*n := by
  rw [show Nat.clog 2 1 = 0 by decide]
  exact Nat.zero_le _

theorem prime_digits (n M p : ℕ) :
    primeWidth (WordSieve.bound n M p) ≤ residue (bits n) (bits M) (bits p) := by
  have h : PrimeTable.limitFor 1 (Radix.requests (WordSieve.bound n M p)) ≤
      tableCap n (loss n) (WordSieve.rounds n M p) :=
    PrimeTable.monotone (Nat.add_le_add (WordSieve.rounds_le n M p) (no_exclusions n))
  exact (Nat.clog_mono_right 2 h).trans (residue_digits n M p)

theorem trial_bound (n M p : ℕ) :
    Radix.requests (WordSieve.bound n M p) ≤ trials (bits n) (bits M) p :=
  (WordSieve.rounds_le n M p).trans (rounds_bound n M p)

theorem store_digits (n M p : ℕ) :
    wideWidth (WordSieve.bound n M p) ≤ accumulator (bits n) (bits M) (bits p) p :=
  Nat.succ_le_succ (Nat.mul_le_mul (prime_digits n M p) (trial_bound n M p))

theorem framed_bound (n M p : ℕ) :
    (PrimeTable.framedTree.run 1 (Radix.requests (WordSieve.bound n M p))).2 ≤
      (n+1)*screening (bits n) (bits M) (bits p) p :=
  (screen_rows (no_exclusions n) (WordSieve.rounds_le n M p)).trans
    (Nat.mul_le_mul_left _ (screen_bound n M p))

end DyadicRank.MomentTail
