import MathProofs.DyadicRank.ReservationRecovery

/-! The exact provider always passes both checks. Carry its
initialization charge and the two credits through dense output. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Reservation (solve fresh fresh_enough provision)
open Discovery.Packed (imageCount)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

def reservedProfile (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  (solve σ N M w old fresh (provision n)).getD (fun _ => 0,0)

def reservedLimit (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  reservationLimit σ N M p + provision n (eligible N p).card (imageCount N p)

theorem reservedProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := reservedProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservedLimit σ N M p := by
  obtain ⟨y,hy,hs⟩ := reservation_spec σ o N hn M w hm hw old fresh (provision n) (fresh_enough N p)
  simp only [reservedProfile,hy,Option.getD_some]
  exact hs

theorem reservedProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (reservedProfile σ N M w old).1 (s,a) = total N w := by
  rw [(reservedProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

theorem reservedLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    let g := cursorWidth n
    let u := walks N
    let m := Discovery.rawCount N
    reservedLimit σ N M p ≤ forwardBudget σ N M p +
      ((8*g+7) + n*(20*g+5) + m*(51*g+15)) +
      Discovery.Reservation.extra n p m u u u (u/p) + provision n (u/p) u := by
  unfold reservedLimit reservationLimit Discovery.Reservation.limit
  rw [ite_eq_right hp.ne']
  exact Nat.add_le_add (Nat.add_le_add_right (scratchLimit_degree σ N M hp) _)
    (Discovery.Reservation.provision_le N hp)

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeReserved (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (reservedProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writeReserved_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writeReserved σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 + reservationSaving N p ≤ reservedLimit σ N M p +
        sendFee (outputBits n M p+1) ((2+p)*n) :=
  sendProfile_spec o N hn w hm hw (reservedProfile σ N M w old) (reservationSaving N p) _
    (reservedProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
