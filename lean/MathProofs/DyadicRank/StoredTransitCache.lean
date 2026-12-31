import MathProofs.DyadicRank.StoredTransitScan

/-! The exclusive position returned by the local writer supplies
the fuel and the read bound. Hold one such image across all calls.
The scan starts with the charge of the single origin addition. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Arena (narrow narrow_ok)
open Batch (bits lt_two_pow)
open StoredJet (Program)
open StoredSink (State drain prepare prepare_spec)
open StoredSource (capacity Saved)
open StoredNumber (width translated)
open StoredOffset (Frame)
open StoredPad (space)
open StoredBuild.Block (move)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {m n p h k t J : ℕ} {P : Program m p}

structure Cache (P : Program m p) where
  bank : Bank
  B : ℕ
  count : ℕ
  valid : count = P.code.length+1
  room : 0+count*StoredSource.width (width m p P.k) < 2^B
  saved : Saved 0 count bank 0 (translated P).code

def capture {d : Bank} (s : State (J+1)) (he : s = prepare J P d)
    (hl : P.code.length ≤ J) (hk : P.k+1 ≤ J) (hd : capacity m p J ≤ d.size) :
    Cache P := by
  have hc := (prepare_spec P hl hk hd).2.2.1
  have hs := (prepare_spec P hl hk hd).2.1
  refine ⟨s.bank,bits (capacity m p J),s.pos.val,by rw [he,hc],?_,?_⟩
  · rw [he,hc]
    exact (StoredSource.fits P hl hk).1.trans_lt (lt_two_pow _)
  · rw [he,hc]
    exact hs

def fee (z : Cache P) (w : ℕ) := w + z.count * rate z.B z.count (width m p P.k) w

def replay (z : Cache P) (A n : ℕ) (a : Frame k (space m p P.k h)) (s : State t) :=
  scan A n p k z.B z.count (width m p P.k) z.bank (origin n p k a.base)
    z.count (narrow (bits z.count) 0) s (width n p k)

theorem replay_eq (z : Cache P) (A n : ℕ) (a : Frame k (space m p P.k h)) (s : State t) :
    replay z A n a s =
      (drain A (move (dest n a) P.code) s,fee z (width n p k)) := by
  let i := narrow (bits z.count) 0
  have hi : i.val = 0 := narrow_ok _ _ (by positivity)
  have he := scan_eq A n a z.room P.code i s (width n p k)
    (by rw [hi,Nat.zero_add]; exact z.valid.symm) (by rw [hi]; exact z.saved)
  rw [← z.valid] at he
  exact he

end DyadicRank.StoredTransit
