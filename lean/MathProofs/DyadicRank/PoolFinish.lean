import MathProofs.DyadicRank.PoolScope
import MathProofs.DyadicRank.ReservationFinish

/-! Charge only the newly packed lengths. The incoming offsets
may be much larger than either of those lengths. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
open Reservation (request pay credit finish_add packingLengths)
variable {n p : ℕ} {N : Input n} {a : Store n}

def overhead (n : ℕ) := 20*cursorWidth n+2

theorem charge_eq (a : Store n) (N : Input n) (p : ℕ) :
    (issued a N p).charge = overhead n := by
  simp only [issued,makeLease,claim_fee,Packed.headWidth,Packed.dataWidth,overhead]
  ring

theorem packing_eq (N : Input n) (p : ℕ) :
    packingLengths (request N p) + credit N p = (Forward.load N p).1.fee :=
  Reservation.packingLengths_eq N p (request N p) (request_eq N p).1 (request_eq N p).2

def finish (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (l : Lease n) (cost : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  finishSized σ M w old (read l.bank l.base b) l.peak (packingLengths l.count) cost

theorem finish_eq (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (ha : Valid a) (hr : Room a (request N p)) :
    pay (credit N p) (finish σ M w old (issued a N p) (Forward.price N p)) =
      forwardProfile σ N M w old := by
  obtain ⟨hv,hp,_,hc⟩ := Forward.loaded N p
  have he := (issued_live ha hr).read_eq (p := p) hv (primeWidth (WordSieve.bound n M p))
  have hz : (issued a N p).peak = (Forward.load N p).1.peak :=
    Fin.ext ((fill_spec ha hr).peak.trans hp.symm)
  have hb : (issued a N p).base = a.top := rfl
  have hk : (issued a N p).count = request N p := rfl
  simp only [finish,finish_add,forwardProfile,finishForward,hb,hk,he,hz,packing_eq,hc]

/-- The reader can resume on the returned memory of a nested call. -/
theorem finish_restored (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (ha : Valid a) (hr : Room a (request N p))
    {b : Store n} (h : Restored (issued a N p).bank b) (cost : ℕ) :
    finish σ M w old {issued a N p with bank := b} cost =
      finish σ M w old (issued a N p) cost := by
  have hl : Live (issued a N p).bank (issued a N p).base (Forward.order N p) := issued_live ha hr
  have he := restored_read (p := p) hl h (Forward.loaded N p).1 (primeWidth (WordSieve.bound n M p))
  simp only [finish,he]

end DyadicRank.Sieve.Pinned.Discovery.Pool
