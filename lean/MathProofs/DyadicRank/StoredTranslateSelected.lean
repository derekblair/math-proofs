import MathProofs.DyadicRank.StoredTranslatePins
import MathProofs.DyadicRank.StoredLayerSigned

/-! Obtain the issued program and its collision certificate from the
metered compiler. Its directory and work arguments are local views
of the first four spans. Only the subsequent playback and queries
run through the absolute port in this theorem. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Batch (bits)
open MomentLocal (quota)
open StoredArena (lengths)
open StoredReserve (Files Image absolute plan accessFee)
open StoredJet (Site)
open StoredMeter (generate)
open StoredLayer (selected selected_reduction)
open StoredChoice (Emits stream_spec)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p r M k l : ℕ} {N : Route.Input n} {d g u : Bank}

set_option maxHeartbeats 4000000 in
theorem selected_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N g) (hroom : StoredThread.space n (Arena.entries N) ≤ g.size)
    (w : Rows n p) (hw : ∀ i, Sieve.small M (w i)) (hi : StoredTraffic.Image l M w u)
    (q : Radix.PrimeTape.Entry) (ho : (16 : ZMod q.val) ≠ 0) :
    let e := Arena.entries N
    let B := WordSieve.bound n M p
    let b := StoredFast.oddBits 2 B
    let L := quota n e r p * StoredNet.coefficient n p b
    let ws := lengths n e p b r L B
    q.val ≤ 2^b → ∀ f : Files ws, Image k ws f d → k+ws.sum ≤ d.size →
      let s : StoredIndex.Space := ⟨f ⟨0,by change 0 < 8; decide⟩,f ⟨1,by change 1 < 8; decide⟩⟩
      let x : StoredDispatch.Work := ⟨f ⟨2,by change 2 < 8; decide⟩,f ⟨3,by change 3 < 8; decide⟩⟩
      let P := ((generate o e p b r g g s).1.atPrime q x).out.1
      let A := bits d.size
      let ps := (plan A ws (addr A k)).spans
      ∃ (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L),
        let z := absolute ps
          (run e b r B q.val P hl hk (StoredPhysical.input n p P.k l M b q.val u)) d
        Window k (k+ws.sum) d z.2.1 ∧ z.2.2 ≤ uniform A n p b L ∧
          ∀ i : Site n p,
            let v := absolute ps (point e b r B l M q.val P hl hk u i) z.2.1
            v.1 = (entry N w i.1 i.2 : ZMod q.val).val ∧
              v.2.1 = z.2.1 ∧ v.2.2 = accessFee A 8 5 b := by
  intro e B b L ws hq f h hd s x P A ps
  have hs : StoredPath.Fits (n+n) (e+2*n) s :=
    ⟨(h.size ⟨0,by change 0 < 8; decide⟩).ge,(h.size ⟨1,by change 1 < 8; decide⟩).ge⟩
  have hx : StoredDispatch.Ready (n+n) b r x :=
    ⟨(h.size ⟨2,by change 2 < 8; decide⟩).ge,(h.size ⟨3,by change 3 < 8; decide⟩).ge⟩
  obtain ⟨hv,_,_⟩ := StoredMeter.issues o hn hr hp ha hg hroom hs b q hq ho x hx
  have valid : StoredPhysical.Valid N L q.val P := hv
  have trace : ∃ es, Emits es P := by
    by_cases hpos : 0 < n
    · change ∃ es, Emits es ((generate o e p b r g g s).1.atPrime q x).out.1
      rw [selected_reduction o hpos]
      let a : Fin n := ⟨0,hpos⟩
      exact ⟨_,(stream_spec a (selected o a e p b r g s q x)).2⟩
    · exact ⟨_,(StoredChoice.binding o e p b r g s q x).property⟩
  obtain ⟨es,he⟩ := trace
  obtain ⟨hwin,hcost,hpins⟩ := pins_spec (e := e) (b := b) (r := r) (L := L) (B := B)
    h hd w hw hi q hq he valid
  exact ⟨valid.2.2.1,valid.2.2.2,hwin,
    hcost.trans (allowance_le A e b r B P valid.2.2.1 valid.2.2.2),hpins⟩

end DyadicRank.StoredTranslate
