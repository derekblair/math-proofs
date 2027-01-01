import MathProofs.DyadicRank.PoolRecovery

/-! Dense transmission needs no access to the leased arrays.
The call returns the released store alongside the optional result. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

theorem limit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    let g := cursorWidth n
    let u := walks N
    let m := rawCount N
    reservationLimit σ N M p + overhead n ≤ forwardBudget σ N M p +
      ((8*g+7) + n*(20*g+5) + m*(51*g+15)) +
      Reservation.extra n p m u u u (u/p) + (20*g+2) := by
  unfold reservationLimit Reservation.limit
  rw [ite_eq_right hp.ne']
  exact Nat.add_le_add_right (Nat.add_le_add_right (scratchLimit_degree σ N M hp) _) _

end DyadicRank.Sieve.Pinned.Discovery.Pool

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ} {a : Discovery.Pool.Store n}

def writePool (a : Discovery.Pool.Store n) (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  let z := Discovery.Pool.solve a σ N M w old
  (z.1.map (sendProfile M),z.2)

set_option maxHeartbeats 800000 in
theorem writePool_spec (ha : Discovery.Pool.Valid a) (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (hr : Discovery.Pool.Room a (Discovery.Reservation.request N p)) :
    ∃ z b, writePool a σ N M w old = (some z,b) ∧ Discovery.Pool.Restored a b ∧
      readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 + reservationSaving N p ≤ reservationLimit σ N M p + Discovery.Pool.overhead n +
        sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨y,b,hy,hb,hs⟩ := Discovery.Pool.solve_spec ha σ o N hn M w hm hw old hr
  exact ⟨sendProfile M y,b,by simp only [writePool,hy,Option.map_some],hb,
    sendProfile_spec o N hn w hm hw y (reservationSaving N p) _ hs⟩

end DyadicRank.Cache.Slots.Deferred.Direct
