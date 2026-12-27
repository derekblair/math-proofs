import MathProofs.DyadicRank.BitmapUniversal

/-! Dense signed output with initialization and selection included.
The one-slot plan has no port-size or per-query length hypothesis. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
open Sieve.Pinned.Discovery.Bitmap (Plan Ports universal universal_ports universal_within
  freshQuery freshQuery_spec)
variable {n p : ℕ} {P : Plan} {N : Input n}

def writeProvisioned (P : Plan) (σ : PrimeTable.Screening) (N : Input n) (M : ℕ)
    (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  (freshQuery P σ N M w old).map (sendProfile M)

theorem writeProvisioned_spec (h : Ports n P) (hs : 0 < P.slots) (hq : Discovery.Bitmap.Within P N p)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    ∃ z, writeProvisioned P σ N M w old = some z ∧
      readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
      z.2 + reservationSaving N p ≤ reservationLimit σ N M p + P.fee n + Discovery.Bitmap.setupFee n P +
        sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨y,hy,ht⟩ := freshQuery_spec h hs hq σ o hn M w hm hw old
  exact ⟨sendProfile M y,by simp only [writeProvisioned,hy,Option.map_some],
    sendProfile_spec o N hn w hm hw y (reservationSaving N p) _ ht⟩

theorem writeUniversal_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    ∃ z, writeProvisioned (universal n) σ N M w old = some z ∧
      readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
      z.2 + reservationSaving N p ≤ reservationLimit σ N M p +
        (universal n).fee n + Discovery.Bitmap.setupFee n (universal n) +
        sendFee (outputBits n M p+1) ((2+p)*n) :=
  writeProvisioned_spec (universal_ports n) Nat.one_pos (universal_within N p)
    σ o hn M w hm hw old

end DyadicRank.Cache.Slots.Deferred.Direct
