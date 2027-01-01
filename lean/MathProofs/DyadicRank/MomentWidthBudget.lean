import MathProofs.DyadicRank.MomentWidthPrepare
import MathProofs.DyadicRank.MomentWidthPrime
import MathProofs.DyadicRank.MomentWidthField
import MathProofs.DyadicRank.MomentWidthScreen
import MathProofs.DyadicRank.MomentWidthRecovery
import MathProofs.DyadicRank.MomentFastSigned

/-! For a fixed pattern all row coefficients use just the five
binary lengths, two address parameters and the field allowance. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct
open MomentGrid (rankScale)

def rowPrice (h e s u j A α m Q : ℕ) :=
  hostPrice h e s u j A α + trials h u m*prime h e u j m α Q + screening h u j m

def estimate (n A α e r M m p Q : ℕ) :=
  let h := bits n
  let u := bits M
  let j := bits m
  e*r*incidence h (bits e) +
    (n+1)*rankScale r p * rowPrice h (bits e) (bits r) u j A α m Q + recovery h u j m

theorem estimate_bound (n A α e r M m p : ℕ) {q Q : ℕ} (hq : q ≤ Q) :
    fastBudget n A α e r M m p q ≤ estimate n A α e r M m p Q := by
  have h := Nat.add_le_add (host_bound n A α e r M m)
    (Nat.mul_le_mul (rounds_bound n M m) (prime_bound n e M m α hq))
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (entry_digits n e))
    (Nat.mul_le_mul_left _ (Nat.add_le_add h (screen_bound n M m)))) (final_bound n M m)

def injectEstimate (n A α e r M p : ℕ) :=
  let b := residue (bits n) (bits M) (bits p)
  estimate n A α e r M p p (injectPrice (bits n) b (bits M) α p)

theorem injection_bound (n A α e r M p : ℕ) :
    injectionFast n A α e r M p ≤ injectEstimate n A α e r M p :=
  estimate_bound n A α e r M p p (inject_bound n M α p (residue_digits n M p))

end DyadicRank.MomentWidth
