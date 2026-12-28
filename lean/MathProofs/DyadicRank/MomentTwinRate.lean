import MathProofs.DyadicRank.MomentTwinOutput
import MathProofs.DyadicRank.MomentTailUniversal

/-! Express the price of a rectangle and the common costs using the
binary lengths of the host order and the weight bound. Use p+2 for
the register and stack widths, but p for all reconstruction widths. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache.Slots (transfer)
open MomentTail MomentWidth Tape.Ram Sieve.Pinned

def unitPrice (h u p : ℕ) :=
  let b := residue h u (bits p)
  workRate p b (registers h (p+2)) (frames h (p+2))

theorem unit_bound (n M p : ℕ) :
    workRate p (primeWidth (WordSieve.bound n M p)) (regWidth n (p+2)) (stackWidth n (p+2)) ≤
      unitPrice (bits n) (bits M) p := by
  have hb := prime_digits n M p
  have ha := register_digits n (p+2)
  have hl := frame_digits n (p+2)
  dsimp only [unitPrice,workRate]
  rw [stepRate_eq,stepRate_eq]
  unfold Tape.Words.price Bits.productCost framePort frameBits transfer
  gcongr

def loadPrice (n h u p : ℕ) :=
  let b := residue h u (bits p)
  depthLimit n (p+2)*initRate b (registers h (p+2)) (frames h (p+2)) + (frames h (p+2)+1)

theorem load_bound (n M p : ℕ) :
    opening n p (primeWidth (WordSieve.bound n M p)) ≤ loadPrice n (bits n) (bits M) p := by
  have hb := prime_digits n M p
  have ha := register_digits n (p+2)
  have hl := frame_digits n (p+2)
  dsimp only [opening,loadPrice,initRate,framePort,frameBits,transfer]
  gcongr

def filePrice (n h u p : ℕ) :=
  2*cells n (p+2)*transfer (registers h (p+2)) (residue h u (bits p)) + 1

def scalePrice (h u p : ℕ) :=
  let b := residue h u (bits p)
  4*(b+1)*u + Bits.productCost b + 2*transfer (registers h (p+2)) b

theorem file_bound (n M p : ℕ) :
    initFee n (p+2) (primeWidth (WordSieve.bound n M p)) + 1 ≤
      filePrice n (bits n) (bits M) p := by
  have hb := prime_digits n M p
  have ha := register_digits n (p+2)
  dsimp only [initFee,filePrice,transfer]
  gcongr

theorem scale_bound (n M p : ℕ) :
    segmentPoint n (p+2) (primeWidth (WordSieve.bound n M p)) M ≤
      scalePrice (bits n) (bits M) p := by
  have hb := prime_digits n M p
  have ha := register_digits n (p+2)
  rw [segmentPoint,pointLimit,conversion,show Nat.clog 2 (M+1) = bits M from rfl]
  dsimp only [scalePrice,Bits.productCost,transfer]
  gcongr

end DyadicRank.MomentTwin
