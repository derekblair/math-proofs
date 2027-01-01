import MathProofs.DyadicRank.PageRun

/-! Charge one successful lifecycle. The claim and release each
read and write one page. Resumption reads one page. The two stack
transfers and the register operations use only the outer width. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth)
open Reservation (pay)
variable {n m p : ℕ} {s : Pages n m} {r : PageStore n m} {N : Input n}
variable {i : Fin m} {t : Ticket n}

def pageTraffic (n m : ℕ) :=
  let d := cursorWidth m
  5 * transfer d (pageWidth n) + 2 * transfer d d + 3*d + 4

theorem pageTraffic_eq (n m : ℕ) :
    pageTraffic n m = 5 * pageBits n + 12 * cursorWidth m + 11 := by
  unfold pageTraffic transfer
  rw [pageWidth_eq]
  ring

def PageStore.reply (r : PageStore n m) (i : Fin m) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (c : ℕ × ℕ) :=
  let y := resume (r.read i) 0 σ M w old c
  (y.map (pay (pageTraffic n m)),(r.retire i).2)

theorem Backed.reuse (h : Backed r s) (ht : Held s i t N p) (G : Input n) (q : ℕ) :
    ((r.retire i).2.claim G q).1 = some (i,fees G q) := by
  obtain ⟨xs,hx⟩ := h.sound
  exact ((h.retire i).2.claim G q).1.trans (hx.reuse ht.reader.ticket G q)

theorem Backed.reply (h : Backed r s) (ht : Held s i t N p)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    ∃ y, r.reply i σ M w old (fees N p) = (some y,(r.retire i).2) ∧
      y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p + pageTraffic n m := by
  obtain ⟨xs,hx⟩ := h.sound
  obtain ⟨y,hy,hc⟩ := ht.reader.balance σ M w old
  obtain ⟨hv,hb⟩ := reservation_bound σ o N hn M w hm hw old hc
  rw [page_charge (hx.pages i) ht.reader ht.heads ht.data] at hb
  refine ⟨pay (pageTraffic n m) y,?_,hv,?_⟩
  · simp only [PageStore.reply,h.read,hy,Option.map_some]
  · change y.2 + pageTraffic n m + _ ≤ _
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right hb _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
