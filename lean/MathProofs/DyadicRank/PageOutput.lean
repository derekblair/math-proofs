import MathProofs.DyadicRank.PageReply
import MathProofs.DyadicRank.BitmapOutput

/-! The caller retains the chosen page number and accounting pair.
Between claim and transmission any commands may intervene, provided
the caller's page is not retired. Setup and other calls are separate. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
open Sieve.Pinned.Discovery.Bitmap
variable {n m p : ℕ} {s : Pages n m} {r : PageStore n m}

def sendPage (r : PageStore n m) (i : Fin m) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (c : ℕ × ℕ) :=
  let z := r.reply i σ M w old c
  (z.1.map (sendProfile M),z.2)

theorem sendPage_spec (h : Backed r s) (hf : r.cursor.val ≠ m)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    ∃ i c, (r.claim N p).1 = some (i,c) ∧
      ∀ ops : List (PageOp n m), PageOp.drop i ∉ ops →
        let b := (r.claim N p).2.run ops
        ∃ z d, sendPage b i σ M w old c = (some z,d) ∧
          readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
          z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
            pageTraffic n m + sendFee (outputBits n M p+1) ((2+p)*n) ∧
          (∃ u, Backed d u) ∧ ∀ (G : Input n) (q : ℕ), (d.claim G q).1 = some (i,fees G q) := by
  obtain ⟨i,t,a,he,ha,ht⟩ := h.accept hf N p
  refine ⟨i,fees N p,he,?_⟩
  intro ops hi
  let b := (r.claim N p).2.run ops
  have hb := ha.run ops
  have hu := ht.survives ha.sound ops hi
  obtain ⟨y,hy,hv,hc⟩ := hb.reply hu σ o hn M w hm hw old
  obtain ⟨hz,hs,hf'⟩ := sendProfile_spec o N hn w hm hw y (reservationSaving N p) _ ⟨hv,hc⟩
  refine ⟨sendProfile M y,(b.retire i).2,?_,hz,hs,hf',⟨_,(hb.retire i).2⟩,hb.reuse hu⟩
  simp only [sendPage,hy,Option.map_some]
  rfl

end DyadicRank.Cache.Slots.Deferred.Direct
