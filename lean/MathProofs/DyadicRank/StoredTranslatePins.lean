import MathProofs.DyadicRank.StoredTranslateRun

/-! A single physical opening serves every role and vertex. For
valid issued code, each query is the residue of the signed pinned
entry. The extra price here counts the absolute transfers only. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Batch (bits)
open StoredReserve (Files Image absolute plan accessFee)
open StoredArena (lengths)
open StoredJet (Site)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n e p b r B k L M l : ℕ} {N : Route.Input n} {u d : Bank}

set_option maxHeartbeats 3600000 in
theorem pins_spec {P : StoredJet.Program n p} {es : List (StoredPulse.Event n p)}
    {f : Files (lengths n e p b r L B)}
    (h : Image k (lengths n e p b r L B) f d)
    (hd : k+(lengths n e p b r L B).sum ≤ d.size)
    (w : Rows n p) (hw : ∀ i, Sieve.small M (w i))
    (hi : StoredTraffic.Image l M w u)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (he : StoredChoice.Emits es P) (hp : StoredPhysical.Valid N L q.val P) :
    let ws := lengths n e p b r L B
    let A := bits d.size
    let ps := (plan A ws (addr A k)).spans
    let hl := hp.2.2.1
    let hk := hp.2.2.2
    let z := absolute ps (run e b r B q.val P hl hk (StoredPhysical.input n p P.k l M b q.val u)) d
    Window k (k+ws.sum) d z.2.1 ∧ z.2.2 ≤ allowance A e b r B P hl hk ∧
      ∀ i : Site n p,
        let v := absolute ps (point e b r B l M q.val P hl hk u i) z.2.1
        v.1 = (entry N w i.1 i.2 : ZMod q.val).val ∧
          v.2.1 = z.2.1 ∧ v.2.2 = accessFee A 8 5 b := by
  intro ws A ps hl hk z
  let x := player e b r B P hl hk
  let s := source n e p b r L B
  let y := StoredSink.prepare L P (f s)
  let t := StoredPhysical.input n p P.k l M b q.val u
  let a := (f x.regs.slot,f x.tape.slot)
  let out := StoredPhysical.sweep b q.val L (P.code.length+1) t y.bank a
  let g := x.mount (Function.update f s y.bank) out.1 out.2.1
  have hs : StoredSource.capacity n p L ≤ (f s).size := (h.size s).ge
  have ha : StoredFile.ready n p b L a := ⟨(h.size x.regs.slot).ge,(h.size x.tape.slot).ge⟩
  obtain ⟨_,hsaved,hm,_⟩ := StoredSink.prepare_spec P hl hk hs
  obtain ⟨_,_,hpin⟩ := StoredPhysical.good (N := N) (P := P) (L := L)
    w hw hi hsaved q hq hp a ha
  obtain ⟨himage,hwin,hcost⟩ := run_spec h hd q.val he hl hk hp.2.1 t
  rw [he.write_eq,hm] at himage
  have hg : Image k ws g z.2.1 := himage
  have hsize : z.2.1.size = d.size := hwin.size
  have hroom : k+ws.sum ≤ z.2.1.size := hd.trans_eq hsize.symm
  refine ⟨hwin,hcost,?_⟩
  intro i
  obtain ⟨hv,_,_,hc⟩ := point_spec hg hroom l M q.val P hl hk u i
  rw [hsize] at hv hc
  have hr : g (file n e p b r L B) = out.1 := x.reg_at _ _ _
  rw [hr] at hv
  exact ⟨hv.trans (hpin i).1,rfl,hc⟩

end DyadicRank.StoredTranslate
