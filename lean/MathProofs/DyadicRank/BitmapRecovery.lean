import MathProofs.DyadicRank.BitmapRates
import MathProofs.DyadicRank.PoolRecovery

/-! The two accounting totals travel with the caller. A resident
query uses only its slot in the current heap to recover the ranges,
the compilation guard and the fee of the packed pass. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (pay credit packingLengths finish_add)
variable {n i p : ℕ} {N : Input n} {a : Heap n} {t : Ticket n}

def finish (a : Heap n) (t : Ticket n) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (cost : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  finishSized σ M w old (Pool.read (store a t.stop) t.base b) t.peak
    (packingLengths t.count) cost

theorem Resident.finish_eq (h : Resident a i t N p) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :
    pay (credit N p) (finish a t σ M w old (Forward.price N p)) = forwardProfile σ N M w old := by
  obtain ⟨hv,_,_,hc⟩ := Forward.loaded N p
  have he := h.live.read_eq (p := p) hv (primeWidth (WordSieve.bound n M p))
  simp only [finish,finish_add,forwardProfile,finishForward,he,h.peak,h.count,Pool.packing_eq,hc]

def resume (a : Heap n) (i : ℕ) (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (c : ℕ × ℕ) :=
  (slot a i).map fun t =>
    pay (c.2 + charge a.book.size t) (finish a t σ M w old c.1)

theorem Resident.balance (h : Resident a i t N p) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :
    ∃ y, resume a i σ M w old (fees N p) = some y ∧
      pay (credit N p) y = pay (Reservation.surcharge N p + charge a.book.size t)
        (scratchProfile σ N M w old) := by
  rw [resume,h.ticket,Option.map_some]
  refine ⟨_,rfl,?_⟩
  rw [scratchProfile_eq,growthProfile_eq,← h.finish_eq σ M w old]
  simp only [fees,pay]
  exact Prod.ext rfl (by dsimp only; ac_rfl)

theorem Resident.result (h : Resident a i t N p) (ha : Valid a) (σ : PrimeTable.Screening)
    (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    ∃ y, resume a i σ M w old (fees N p) = some y ∧
      y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p + limit a := by
  obtain ⟨y,hy,hb⟩ := h.balance σ M w old
  obtain ⟨he,hc⟩ := reservation_bound σ o N hn M w hm hw old hb
  exact ⟨y,hy,he,hc.trans (Nat.add_le_add_left (charge_le ha h.ticket) _)⟩

theorem Resident.sum (h : Resident a i t N p) (ha : Valid a) (σ : PrimeTable.Screening)
    (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    ∃ y, resume a i σ M w old (fees N p) = some y ∧
      ∀ s : Role p, ∑ x, y.1 (s,x) = total N w := by
  obtain ⟨y,hy,he,_⟩ := h.result ha σ o hn M w hm hw old
  exact ⟨y,hy,fun s => by rw [he]; exact sum_entry o N hn w hm hw s⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
