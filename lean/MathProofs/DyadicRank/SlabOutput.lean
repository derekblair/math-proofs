import MathProofs.DyadicRank.SlabRun
import MathProofs.DyadicRank.PageOutput

/-! Recover dense signed output from a suspended call on the bit
bank. The logical fee of Section 192 is retained for comparison. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
open Sieve.Pinned.Discovery.Bitmap
variable {n m p k : ℕ} {s : Pages n m} {r : PageStore n m} {orig a : Slab.Bank}

def sendSlab (k : ℕ) (a : Slab.Bank) (i : Fin m) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (c : ℕ × ℕ) :=
  let y := resume (Slab.page n k a i) 0 σ M w old c
  ((y.map (Discovery.Reservation.pay (pageTraffic n m))).map (sendProfile M),
    (Slab.drop n k a i).2)

theorem sendSlab_spec (h : Slab.Mirror k orig a r) (hr : Backed r s)
    (hf : Slab.top n m k a ≠ m)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    ∃ i c, (Slab.claim m k a N p).1 = some (i,c) ∧
      ∀ ops : List (PageOp n m), PageOp.drop i ∉ ops →
        let b := Slab.run k (Slab.claim m k a N p).2 ops
        ∃ z d, sendSlab k b i σ M w old c = (some z,d) ∧
          readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
          z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
            pageTraffic n m + sendFee (outputBits n M p+1) ((2+p)*n) ∧
          Slab.Window k (Slab.stop n m k) orig d ∧
          (∃ (q : PageStore n m) (u : Pages n m), Slab.Mirror k orig d q ∧ Backed q u) ∧
          ∀ (G : Input n) (j : ℕ), (Slab.claim m k d G j).1 = some (i,fees G j) := by
  rw [h.top_eq] at hf
  obtain ⟨i,c,he,hu⟩ := sendPage_spec hr hf σ o N hn M w hm hw old
  obtain ⟨hc,ha⟩ := h.claim N p
  refine ⟨i,c,hc.trans he,?_⟩
  intro ops hi
  let b := Slab.run k (Slab.claim m k a N p).2 ops
  let t := (r.claim N p).2.run ops
  have hb := ha.run (hr.claim N p).2 ops
  have ht := (hr.claim N p).2.run ops
  have hd := (hb.drop ht i).2
  obtain ⟨z,d,hz,hv,hs,hcost,_,hnxt⟩ := hu ops hi
  have eq := congrArg Prod.snd hz
  change (t.retire i).2 = d at eq
  refine ⟨z,(Slab.drop n k b i).2,?_,hv,hs,hcost,hd.frame,
    ⟨_,_,hd,(ht.retire i).2⟩,?_⟩
  · have hy : (sendPage t i σ M w old c).1 = some z := congrArg Prod.fst hz
    have hp : Slab.page n k b i = t.read i := hb.page_eq i
    rw [sendSlab,hp]
    exact Prod.ext hy rfl
  · intro G j
    rw [← eq] at hnxt
    exact (hd.claim G j).1.trans (hnxt G j)

end DyadicRank.Cache.Slots.Deferred.Direct
