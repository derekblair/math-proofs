import MathProofs.DyadicRank.MomentTailWidth

/-! A per-walk coefficient in digit lengths, and prices for setting
up one residue and finishing one output coordinate at that residue. -/
noncomputable section
namespace DyadicRank.MomentTail
open Batch (bits)
open Sieve.Pinned MomentWidth
open Tape.Ram (deliveredRate deliveredRate_eq initRate framePort frameBits)
open Cache.Slots (transfer)

def walkPrice (h u p : ℕ) :=
  slope p h h (residue h u (bits p)) (registers h p) (frames h p) (trials h u p)

theorem slope_mono (p h : ℕ) {d b a L t D B A J T : ℕ}
    (hd : d ≤ D) (hb : b ≤ B) (ha : a ≤ A) (hl : L ≤ J) (ht : t ≤ T) :
    slope p d h b a L t ≤ slope p D h B A J T := by
  have hs : setupRate b a L ≤ setupRate B A J := by
    unfold setupRate initRate framePort frameBits transfer
    gcongr
  have hw : deliveredRate b a L ≤ deliveredRate B A J := by
    rw [deliveredRate_eq,deliveredRate_eq]
    unfold Tape.Words.price Bits.productCost framePort frameBits transfer
    gcongr
  unfold slope
  gcongr

theorem perWalk_bound (n M p : ℕ) : perWalk n M p ≤ walkPrice (bits n) (bits M) p :=
  slope_mono p (bits n) (height_digits n) (prime_digits n M p) (register_digits n p)
    (frame_digits n p) (trial_bound n M p)

def startFee (n h u p : ℕ) :=
  let b := residue h u (bits p)
  2*cells n p*transfer (registers h p) b + (b+2+1)

def pointFee (h u p : ℕ) :=
  let b := residue h u (bits p)
  4*(b+1)*u + Bits.productCost b + 2*transfer (registers h p) b

theorem start_bound (n M p : ℕ) :
    let b := primeWidth (WordSieve.bound n M p)
    initFee n p b + (b+2+1) ≤ startFee n (bits n) (bits M) p := by
  have hb := prime_digits n M p
  have ha := register_digits n p
  dsimp only [initFee,startFee,transfer]
  gcongr

theorem point_bound (n M p : ℕ) :
    segmentPoint n p (primeWidth (WordSieve.bound n M p)) M ≤ pointFee (bits n) (bits M) p := by
  have hb := prime_digits n M p
  have ha := register_digits n p
  rw [segmentPoint,pointLimit,conversion,show Nat.clog 2 (M+1) = bits M from rfl]
  dsimp only [pointFee,Bits.productCost,transfer]
  gcongr

end DyadicRank.MomentTail
