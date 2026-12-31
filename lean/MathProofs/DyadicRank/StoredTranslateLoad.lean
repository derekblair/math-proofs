import MathProofs.DyadicRank.StoredTranslateStage

/-! One physical command stream for emission and staging. Compare
with the choice writer actually used by the signed client. The
input is its certified code, not a trace of memory accesses. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Batch (bits lt_two_pow)
open StoredReserve (Files Image plan absolute absolute_spec)
open StoredArena (lengths)
open StoredNumber (Reg)
open StoredBatch.Packed (space)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n e p b r L B k : ℕ} {f : Files (lengths n e p b r L B)} {d : Bank}
  {P : StoredJet.Program n p} {es : List (StoredPulse.Event n p)}

set_option maxHeartbeats 2200000 in
theorem load_spec (h : Image k (lengths n e p b r L B) f d)
    (hd : k+(lengths n e p b r L B).sum ≤ d.size)
    (q : ℕ) (he : StoredChoice.Emits es P)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (hp : Tape.Ram.SimpleCode P.code) :
    let ws := lengths n e p b r L B
    let A := bits d.size
    let s := source n e p b r L B
    let t := frames n e p b r L B
    let y := StoredChoice.write P.k L es (f s)
    let z := StoredOnce.stage (Reg n p P.k) (bits (StoredSource.capacity n p L))
      y.pos.val q b (bits (space n p b L)) 0 y.bank (f t)
    let v := absolute (plan A ws (addr A k)).spans (load e b r B q P hl hk) d
    Image k ws (Function.update (Function.update f s y.bank) t z.1) v.2.1 ∧
      Window k (k+ws.sum) d v.2.1 ∧
      v.2.2 = price A n p P.k b (P.code.length+1) := by
  have hs : StoredSource.capacity n p L ≤ (f (source n e p b r L B)).size :=
    (h.size (source n e p b r L B)).ge
  obtain ⟨_,hi,hw,hc⟩ := absolute_spec (hd.trans_lt (lt_two_pow _)) (load e b r B q P hl hk) h
  rw [load_run (bits d.size) e b r B q P hl hk hp f hs] at hi hc
  dsimp only
  rw [he.write_eq]
  exact ⟨hi,hw,hc⟩

end DyadicRank.StoredTranslate
