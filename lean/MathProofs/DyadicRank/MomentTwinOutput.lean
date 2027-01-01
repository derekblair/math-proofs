import MathProofs.DyadicRank.MomentTwinFeed

/-! A mask table can be shared across primes. Allow two label reads,
two panel lookups and three mask writes per vertex in a rectangle,
plus reading the pair of labels. Formula generation remains separate. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open Cache.Slots (transfer)
open Cache.Slots.Deferred.Direct (sendProfile sendProfile_spec sendFee outputBits)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def maskRate (h : ℕ) := 2*transfer h h + 4*(h+1) + 2*h + 3*transfer h 1 + 2

def Plan.profile (P : Plan n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let b := primeWidth (WordSieve.bound n M p)
  let m := start n p b
  let y := recoverFeed PrimeTable.framedTree M (P.feed b M w) m.1 old
  (y.1,P.volume*maskRate (bits n) + m.2 + y.2)

def Plan.limit (P : Plan n) (M p : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  P.volume*maskRate (bits n) + opening n p b +
    feedLimit PrimeTable.framedTree n M p (initFee n (p+2) b + P.cap p b)
      (segmentPoint n (p+2) b M)

variable {P : Plan n} {N : Route.Input n}

set_option maxHeartbeats 800000 in
theorem Plan.Sound.profile_spec (h : P.Sound N) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := P.profile M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ P.limit M p := by
  let b := primeWidth (WordSieve.bound n M p)
  obtain ⟨hs,hc⟩ := start_spec n p b
  obtain ⟨he,hf⟩ := recoverFeed_spec PrimeTable.framedTree o N hn M w hm hw old
    (ok := fun r : Bank n p b => r.size = depthLimit n (p+2))
    (u := (start n p b).1) hs (h.feed_good (b := b) w hw)
  exact ⟨he,Nat.add_le_add (Nat.add_le_add_left hc _) hf⟩

def Plan.write (P : Plan n) (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (P.profile M w old)

def Plan.charge (P : Plan n) (M p : ℕ) :=
  P.limit M p + sendFee (outputBits n M p+1) ((2+p)*n)

set_option maxHeartbeats 800000 in
theorem Plan.Sound.write_spec (h : P.Sound N) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := P.write M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ P.charge M p :=
  sendProfile_spec o N hn w hm hw (P.profile M w old) 0 _ (h.profile_spec o hn M w hm hw old)

end DyadicRank.MomentTwin
