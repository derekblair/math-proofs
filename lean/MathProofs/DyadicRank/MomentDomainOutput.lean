import MathProofs.DyadicRank.MomentDomainFeed

/-! A mask table can be shared across primes. Allow two label reads,
two panel lookups and three mask writes per vertex in a rectangle,
plus reading the pair of labels. Formula generation remains separate. -/
noncomputable section
namespace DyadicRank.MomentDomain
open Batch (bits)
open Cache (readInts)
open Cache.Slots (transfer)
open Cache.Slots.Deferred.Direct (sendProfile sendProfile_spec sendFee outputBits)
open Sieve Sieve.Pinned
open MomentTwin (Plan Bank opening start start_spec maskRate)
variable {n p : ℕ}

def profile (P : Plan n) (N : Route.Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let b := primeWidth (WordSieve.bound n M p)
  let m := start n p b
  let y := recoverFeed PrimeTable.framedTree M (feed P N b M w) m.1 old
  (y.1,MomentTicket.volume P N*maskRate (bits n) + m.2 + y.2)

def limit (P : Plan n) (N : Route.Input n) (M p : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  MomentTicket.volume P N*maskRate (bits n) + opening n p b +
    feedLimit PrimeTable.framedTree n M p (initFee n (p+2) b + cap P N p b)
      (segmentPoint n (p+2) b M)

variable {P : Plan n} {N : Route.Input n}

set_option maxHeartbeats 800000 in
theorem profile_spec (h : P.Sound N) (hp : 0 < p) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := profile P N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ limit P N M p := by
  let b := primeWidth (WordSieve.bound n M p)
  obtain ⟨hs,hc⟩ := start_spec n p b
  obtain ⟨he,hf⟩ := recoverFeed_spec PrimeTable.framedTree o N hn M w hm hw old
    (ok := fun r : Bank n p b => r.size = depthLimit n (p+2))
    (u := (start n p b).1) hs (feed_good (b := b) h hp w hw)
  exact ⟨he,Nat.add_le_add (Nat.add_le_add_left hc _) hf⟩

def write (P : Plan n) (N : Route.Input n) (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (profile P N M w old)

def charge (P : Plan n) (N : Route.Input n) (M p : ℕ) :=
  limit P N M p + sendFee (outputBits n M p+1) ((2+p)*n)

set_option maxHeartbeats 800000 in
theorem write_spec (h : P.Sound N) (hp : 0 < p) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := write P N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ charge P N M p :=
  sendProfile_spec o N hn w hm hw (profile P N M w old) 0 _ (profile_spec h hp o hn M w hm hw old)

end DyadicRank.MomentDomain
