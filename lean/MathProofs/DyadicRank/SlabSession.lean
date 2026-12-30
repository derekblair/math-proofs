import MathProofs.DyadicRank.SlabDropFee

/-! Derive the success conditions of the probe ledger from the
initial cursor and the absence of a release of the held page. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n m k : ℕ} {orig a : Bank} {r : PageStore n m} {s : Pages n m}

theorem Mirror.session (h : Mirror k orig a r) (hr : Backed r s)
    (hf : top n m k a ≠ m) (N : Input n) (p : ℕ) :
    ∃ i, (Slab.claim m k a N p).1 = some (i,fees N p) ∧
      ∀ ops : List (PageOp n m), PageOp.drop i ∉ ops →
        let b := Slab.run k (Slab.claim m k a N p).2 ops
        (Slab.drop n k b i).1 = true ∧
        (Slab.meterClaim m k a N p).2 + (fetch (pageWidth n) (k+i.val*pageWidth n) b).2 +
          (meterDrop n k b i).2 = 5*pageBits n + 6*cursorWidth m := by
  rw [h.top_eq] at hf
  obtain ⟨i,t,u,he,hu,ht⟩ := hr.accept hf N p
  have hc := (h.claim N p).1.trans he
  refine ⟨i,hc,?_⟩
  intro ops hi
  let b := Slab.run k (Slab.claim m k a N p).2 ops
  have hb := (h.claim N p).2.run hu ops
  have hp : page n k b i = (pageRun u ops).atPage i :=
    (hb.page_eq i).trans ((hu.run ops).read i)
  have hs := (ht.survives hu.sound ops hi).reader.ticket
  have hd : (Slab.drop n k b i).1 = true := by
    simp only [Slab.drop,hp,release,hs]
  exact ⟨hd,call_probes N p i b (by rw [hc]; simp) hd⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
