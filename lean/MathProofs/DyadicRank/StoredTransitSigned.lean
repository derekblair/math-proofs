import MathProofs.DyadicRank.StoredTransitFeed

/-! Delivery from a supplied ordered host. This is the accounting
for the two writers, tensor normalization, local wiring, scratch
recurrence, transport, playback and signed recovery. In particular
there is no claim that the price covers graph compilation. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Batch (bits)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (paid)
open StoredSink (price)
open StoredTraffic (Image)
open StoredCover (reply)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open MomentLocal (quota)
open StoredNet (coefficient)
variable {n p M r j l : ℕ} {N : Route.Input n} {u : Bank}

set_option maxHeartbeats 2400000 in
theorem signed (o : Order (Fin n)) (h : 0 < n) (hn : ∀ i, i ∉ N i) (hp : 3 ≤ p)
    (hr : 1 ≤ r) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u) :
    let B := bound n M p
    let b := oddBits 2 B
    let L := limit N p b r
    ∀ d, StoredSource.ready n p b L d →
    ∀ (i : ℕ) (scratch : Bank), i+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (old : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let z := StoredTraffic.odd B i scratch (feed o h hn hp hr ha b M l u) d old j a
      reply N M w j a z ∧ z.2 + paid n p B ≤
        StoredPhysical.charge n M p (quota n (Arena.entries N) r p) (coefficient n p b) j l i
          (price n p L+allowance n p L) := by
  intro B b L d hd i scratch hs old a hout
  have hQ : n ≤ quota n (Arena.entries N) r p :=
    (Nat.le_succ _).trans (MomentLocal.quota_base _ _ hr hp).1
  exact StoredPhysical.deliver (ok := StoredSource.ready n p b L) o hn w hm hw
    (coefficient n p b) l (price n p L+allowance n p L) hQ
    (feed o h hn hp hr ha b M l u) d hd (good o h hn hp hr ha w hw hi) i scratch hs old a hout

end DyadicRank.StoredTransit
