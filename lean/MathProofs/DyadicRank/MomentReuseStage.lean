import MathProofs.DyadicRank.MomentReuseFeed
import MathProofs.DyadicRank.MomentWireOutput

/-! Expose the final work component of the very frame being decoded.
The first projection has the previous signed data and cost by reduction. -/
noncomputable section
namespace DyadicRank.MomentReuse
open Cache.Slots.Deferred.Direct (sendProfile)
open MomentWire (Cells space feed staged)
open MomentSingle (Expr Agrees)
open Sieve Sieve.Pinned
open Radix (requests certified)
variable {n p K L M : ℕ}

def stage (K L M : ℕ) (f : Expr n p) (w : Rows n p) (s : Cells)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let B := WordSieve.bound n M p
  let b := primeWidth B
  let k := wideWidth B
  let σ := PrimeTable.framedTree
  let ps := σ.run 1 (requests B)
  let x := Radix.Joint.sweep (Radix.Joint.update b k B (feed K L b M f w))
    (Radix.Joint.start (Role p × Fin n) s) (certified σ 1 B Nat.one_pos)
    (primes_fit σ B) (Radix.PrimeTape.Shift.supplied σ 1 B Nat.one_pos) old
  let y := Radix.Joint.close k B x
  let d := Radix.Joint.delivery b k (requests B) (Fintype.card (Role p × Fin n))
  (sendProfile M (y.1,ps.2+(y.2+d)),x.work)

theorem stage_data (K L M : ℕ) (f : Expr n p) (w : Rows n p) (s : Cells)
    (old : InitialBank (WordSieve.bound n M p)) :
    (stage K L M f w s old).1 = staged K L M f w s old := rfl

set_option maxHeartbeats 1200000 in
theorem stage_keeps {N : Route.Input n} {f : Expr n p} (ha : Agrees f N)
    (hf : Tape.Ram.SimpleFormula f) (hp : f.peak ≤ K) (hl : f.size ≤ L)
    (w : Rows n p) (hw : ∀ j, small M (w j)) {s : Cells} (hs : space n K L M p ≤ s.length)
    (old : InitialBank (WordSieve.bound n M p)) :
    Keeps (space n K L M p) s (stage K L M f w s old).2 := by
  let B := WordSieve.bound n M p
  let σ := PrimeTable.framedTree
  exact sweep_keeps (wideWidth B) B (feed K L (primeWidth B) M f w) hs
    (certified σ 1 B Nat.one_pos) (primes_fit σ B)
    (Radix.PrimeTape.Shift.supplied σ 1 B Nat.one_pos) old
    (feed_keeps ha hf hp hl w hw)

end DyadicRank.MomentReuse
