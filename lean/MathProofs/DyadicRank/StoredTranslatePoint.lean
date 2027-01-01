import MathProofs.DyadicRank.StoredTranslateSeed

/-! One weighted site request through the register span. The packed
external weight input remains a separate bank, as in the client. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Batch (bits lt_two_pow)
open StoredJet (Site)
open StoredNumber (Reg index)
open StoredArena (lengths)
open StoredReserve (Program Files localRun Image absolute plan absolute_spec)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n e p b r L B k : ℕ}

def point (e b r B l M q : ℕ) (P : StoredJet.Program n p) (hl : P.code.length ≤ L)
    (hk : P.k+1 ≤ L) (u : Bank) (i : Site n p) : Program (lengths n e p b r L B) ℕ :=
  let s := registers e b r B P hl hk
  chain (s.get (index (.inl i : Reg n p P.k))) fun g =>
    let z := StoredTraffic.load l M b q u i
    .done (Bits.times b q z.1 b g.val).1

theorem point_run (A e b r B l M q : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (u : Bank) (i : Site n p)
    (f : Files (lengths n e p b r L B)) :
    let y := StoredPhysical.point n p P.k l M b q L u (f (file n e p b r L B)) i
    localRun A (point e b r B l M q P hl hk u i) f =
      (y.1,f,StoredReserve.accessFee A 8 5 b) := by
  have h : 0+Fintype.card (Reg n p P.k)*b < 2^bits (StoredFile.capacity n p b L) :=
    (StoredFile.fits b P hl hk).1.trans_lt (lt_two_pow _)
  simp only [point,chain_run,Block.get_run,localRun,Nat.add_zero]
  simp only [StoredPhysical.point,
    StoredNumber.read,MomentPacked.Cursor.get_eq _ _ h,registers,Block.rate,file,lengths,
    List.length_cons,List.length_nil]

set_option maxHeartbeats 1200000 in
theorem point_spec {f : Files (lengths n e p b r L B)} {d : Bank}
    (h : Image k (lengths n e p b r L B) f d) (hd : k+(lengths n e p b r L B).sum ≤ d.size)
    (l M q : ℕ) (P : StoredJet.Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (u : Bank) (i : Site n p) :
    let ws := lengths n e p b r L B
    let A := bits d.size
    let y := StoredPhysical.point n p P.k l M b q L u (f (file n e p b r L B)) i
    let v := absolute (plan A ws (addr A k)).spans (point e b r B l M q P hl hk u i) d
    v.1 = y.1 ∧ Image k ws f v.2.1 ∧ Window k (k+ws.sum) d v.2.1 ∧
      v.2.2 = StoredReserve.accessFee A 8 5 b := by
  obtain ⟨hv,hi,hw,hc⟩ := absolute_spec (hd.trans_lt (lt_two_pow _))
    (point e b r B l M q P hl hk u i) h
  rw [point_run (bits d.size) e b r B l M q P hl hk u i f] at hv hi hc
  exact ⟨hv,hi,hw,hc⟩

end DyadicRank.StoredTranslate
