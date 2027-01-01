import MathProofs.DyadicRank.StoredTransitPipe
import MathProofs.DyadicRank.StoredTransitRoom
import MathProofs.DyadicRank.StoredTranslateStage

/-! Specialize the adaptive program to the sixth-indexed span as
a source and the fourth-indexed span as a destination. These are
zero-based indices. The same local block survives the transfer. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open StoredTranslate (Block frames writer)
open StoredReserve (Files Image absolute plan absolute_spec)
open StoredLayer (footprint share)
open StoredArena (lengths)
open StoredNumber (width translated)
open StoredOffset (Frame)
open StoredPad (space)
open StoredBuild.Block (move)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n e p b r L B k h : ℕ} {d : Bank}

def cacheBlock (e r B : ℕ) (P : StoredJet.Program (n+n) p) (hp : 3 ≤ p) (hb : 1 ≤ b)
    (hf : footprint P ≤ share p L) :
    Block (lengths n e p b r L B) (P.code.length+1)
      (StoredSource.width (width (n+n) p P.k)) := by
  have hl : P.code.length ≤ share p L := by unfold footprint at hf; omega
  have hk : P.k+1 ≤ share p L := by unfold footprint at hf; omega
  exact ⟨frames n e p b r L B,(StoredSource.fits P hl hk).1.trans (reuse hp hb hf)⟩

set_option maxHeartbeats 2400000 in
theorem pipe_spec (P : StoredJet.Program (n+n) p) (Q : StoredJet.Program n p)
    (hp : 3 ≤ p) (hb : 1 ≤ b) (hf : footprint P ≤ share p L) (hk : Q.k+1 ≤ L)
    (a : Frame Q.k (space (n+n) p P.k h)) (j : Word (bits (L+1)))
    (hj : j.val+P.code.length ≤ L+1) (f : Files (lengths n e p b r L B))
    (hi : Image k (lengths n e p b r L B) f d)
    (hd : k+(lengths n e p b r L B).sum ≤ d.size)
    (hs : StoredSource.Saved 0 (P.code.length+1) (f (frames n e p b r L B)) 0
      (translated P).code) :
    let ws := lengths n e p b r L B
    let src := cacheBlock e r B P hp hb hf
    let dst := writer e b r B Q hk
    let A := bits d.size
    let D := bits (StoredSource.capacity n p L)
    let z := absolute (plan A ws (addr A k)).spans (pipe src dst (origin n p Q.k a.base)
      (P.code.length+1) (narrow (bits (P.code.length+1)) 0) j) d
    let y := StoredSink.drain D (move (dest n a) P.code) ⟨f dst.slot,j,0⟩
    Image k ws (Function.update f dst.slot y.bank) z.2.1 ∧
      Window k (k+ws.sum) d z.2.1 ∧
      z.2.2 = (P.code.length+1)*src.rate A + P.code.length*dst.rate A := by
  intro ws src dst A D z y
  let i := narrow (bits (P.code.length+1)) 0
  have he : i.val = 0 := narrow_ok _ _ (by positivity)
  have hn : src.slot ≠ dst.slot := by
    intro h
    have hh : (6 : ℕ) = 4 := congrArg Fin.val h
    omega
  have hx := pipe_run A n a src dst hn ((StoredSink.fits n p hk).trans_lt (lt_two_pow _))
    P.code f i j (f dst.slot) 0 (by rw [he,Nat.zero_add]) hj (by rw [he]; exact hs)
  have hu : Function.update f dst.slot (f dst.slot) = f := by
    funext v
    by_cases hv : v = dst.slot
    · subst v; rw [Function.update_self]
    rw [Function.update_of_ne hv]
  rw [hu] at hx
  obtain ⟨_,hv,hw,hc⟩ := absolute_spec (hd.trans_lt (lt_two_pow _))
    (pipe src dst (origin n p Q.k a.base) (P.code.length+1) i j) hi
  rw [hx] at hv hc
  exact ⟨hv,hw,hc⟩

end DyadicRank.StoredTransit
