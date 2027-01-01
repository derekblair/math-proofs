import MathProofs.DyadicRank.ReservationOutput
import MathProofs.DyadicRank.DestinationRecovery

/-! The signed runs share the same scratch baseline. Comparing
the two one-time charges therefore needs no prime-count estimate. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Reservation (pay credit provision fresh fresh_enough solve_eq)
open Discovery.Packed (imageCount)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

def reservedFee (N : Input n) (p : ℕ) :=
  Discovery.Reservation.surcharge N p + provision n (eligible N p).card (imageCount N p)

theorem reservedProfile_balance (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    pay (credit N p) (reservedProfile σ N M w old) =
      pay (reservedFee N p) (scratchProfile σ N M w old) := by
  obtain ⟨y,hy,hb⟩ := solve_eq σ N M w old fresh (provision n) (fresh_enough N p)
  rw [reservedProfile,hy,Option.getD_some]
  exact hb

theorem reserved_vs_growth (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    let r := reservedProfile σ N M w old
    let d := destinationProfile σ N M w old
    r.1 = d.1 ∧ (r.2 ≤ d.2 ↔
      reservedFee N p ≤ Discovery.Destination.surcharge N p + credit N p) := by
  have hb := reservedProfile_balance σ N M w old
  have hc := congrArg Prod.snd hb
  simp only [pay] at hc
  dsimp only
  rw [destinationProfile_eq]
  have ha := congrArg Prod.fst hb
  refine ⟨ha,?_⟩
  omega

theorem reservedProfile_empty (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (he : (eligible N p).card = 0) :
    reservedProfile σ N M w old =
      pay (18*cursorWidth n+8) (scratchProfile σ N M w old) := by
  have hz : credit N p = 0 := by rw [credit,Discovery.Forward.empty_images he,zero_mul]
  have hf : reservedFee N p = 18*cursorWidth n+8 := by
    simp only [reservedFee,Discovery.Reservation.surcharge,he,Discovery.Reservation.extra_zero,
      Discovery.Forward.empty_images he,Discovery.Reservation.provision_eq]
    ring
  have hb := reservedProfile_balance σ N M w old
  rw [hz,hf] at hb
  exact hb

end DyadicRank.Sieve.Pinned
