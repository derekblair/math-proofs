import MathProofs.DyadicRank.BitmapBound
import MathProofs.DyadicRank.BitmapReturn

/-! A complete signed call charges the scans using the occupancy
at entry. Releasing the slot precedes dense transmission. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (request)
variable {n p i : ℕ} {a : Heap n} {N : Input n}

def solve (a : Heap n) (i : ℕ) (σ : PrimeTable.Screening)
    (N : Input n) (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  match acquire a i N p with
  | (none,b) => (none,b)
  | (some c,b) => (resume b i σ M w old c,(release b i).2)

theorem solve_reject (ha : Valid a) (h : ¬ Available a i (request N p))
    (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    solve a i σ N M w old = (none,a) := by
  rw [solve,(acquire_reject ha i N p).mpr h]

theorem solve_spec (ha : Valid a) (h : Available a i (request N p))
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    ∃ y c, solve a i σ N M w old = (some y,c) ∧ Returned a c ∧
      y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p + budget a N p := by
  obtain ⟨b,t,hb,hp,he⟩ := acquire_spec ha h
  obtain ⟨y,hy,hc⟩ := hp.reader.balance σ M w old
  obtain ⟨hr,hf⟩ := release_spec hp.valid hp.reader.ticket
  obtain ⟨hv,hu⟩ := reservation_bound σ o N hn M w hm hw old hc
  exact ⟨y,clearSlot b i t,by simp only [solve,hb,hy,hr],returned ha h.1 hp hf,hv,
    hu.trans (Nat.add_le_add_left (hp.charge_le ha h he) _)⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p i : ℕ} {a : Discovery.Bitmap.Heap n} {N : Input n}

def writeBitmap (a : Discovery.Bitmap.Heap n) (i : ℕ) (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  let z := Discovery.Bitmap.solve a i σ N M w old
  (z.1.map (sendProfile M),z.2)

theorem writeBitmap_spec (ha : Discovery.Bitmap.Valid a)
    (h : Discovery.Bitmap.Available a i (Discovery.Reservation.request N p))
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    ∃ z c, writeBitmap a i σ N M w old = (some z,c) ∧ Discovery.Bitmap.Returned a c ∧
      readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
      z.2 + reservationSaving N p ≤ reservationLimit σ N M p + Discovery.Bitmap.budget a N p +
        sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨y,c,hy,hc,hs⟩ := Discovery.Bitmap.solve_spec ha h σ o hn M w hm hw old
  exact ⟨sendProfile M y,c,by simp only [writeBitmap,hy,Option.map_some],hc,
    sendProfile_spec o N hn w hm hw y (reservationSaving N p) _ hs⟩

end DyadicRank.Cache.Slots.Deferred.Direct
