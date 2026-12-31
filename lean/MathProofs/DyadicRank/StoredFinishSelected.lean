import MathProofs.DyadicRank.StoredFinishSigned
import MathProofs.DyadicRank.StoredMeterIssue

/-! Invoke the metered generator on the supplied encoded input,
directory space and work space. Its issued programs need no external
validity assumption. Compiler accesses are still on the logical side. -/
noncomputable section
namespace DyadicRank.StoredFinish
open MomentLocal (quota)
open StoredArena (lengths)
open StoredMeter (generate)
open StoredFast (oddBits)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M k l : ℕ} {N : Route.Input n} {g u d : Bank}
  {s : StoredIndex.Space} {x : StoredDispatch.Work}

def selected (o : Order (Fin n)) (e p b r : ℕ) (g : Bank)
    (s : StoredIndex.Space) (x : StoredDispatch.Work) : StoredJet.Family n p :=
  let t := (generate o e p b r g g s).1
  fun q => (t.atPrime q x).out.1

set_option maxHeartbeats 3600000 in
theorem selected_spec (o : Order (Fin n)) (hn : ∀ v, v ∉ N v)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (hi : StoredTraffic.Image l M w u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N g) (hroom : StoredThread.space n (Arena.entries N) ≤ g.size)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s) :
    let e := Arena.entries N
    let B := WordSieve.bound n M p
    let b := oddBits 2 B
    let L := quota n e r p * StoredNet.coefficient n p b
    StoredDispatch.Ready (n+n) b r x →
    k+(lengths n e p b r L B).sum ≤ d.size →
      Reply N w M e r L k d (signed e r L l M u (selected o e p b r g s x) k d) := by
  intro e B b L hx hd
  refine signed_spec o hn e r L w hm hw hi (selected o e p b r g s x) ?_ hd
  intro q hq ho
  exact (StoredMeter.issues o hn hr hp ha hg hroom hs b q hq ho x hx).1

end DyadicRank.StoredFinish
