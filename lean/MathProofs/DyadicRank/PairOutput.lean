import MathProofs.DyadicRank.PairRecovery
import MathProofs.DyadicRank.ProfileOutput

/-! Copy the dense signed output from the simultaneous tape solver. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeTape (σ : PrimeTable.Screening) (ρ : ℕ) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (tapeProfile σ ρ N M w old)

set_option maxHeartbeats 800000 in
theorem writeTape_spec (σ : PrimeTable.Screening) (ρ : ℕ) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := writeTape σ ρ N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ tapeLimit σ ρ N M p + sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw (tapeProfile σ ρ N M w old) 0 _
    (tapeProfile_spec σ ρ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
