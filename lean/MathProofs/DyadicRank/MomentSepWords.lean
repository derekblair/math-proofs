import MathProofs.DyadicRank.MomentSepSplit
import MathProofs.DyadicRank.MomentJointSumPin

/-! The parent mask bounds the signed sum at each common address. -/
noncomputable section
namespace DyadicRank.MomentSep
open Arena (Word)
open Cache (index readInt readInts)
open Cache.Slots.Deferred.Direct (outputBits)
open MomentSplice (fields atWord)
open Route (Input)
open Sieve Sieve.Pinned
open MomentJoint (at_pin entry_lt read_sum sumImage)
variable {n p M : ℕ} {N : Input n} {wl wr w : Rows n p}

theorem sum_pins (ha : Adds N wl wr w) (hw : ∀ j, small M (w j))
    {x y : Array (Word (outputBits n M p+1))} (hx : x.size = fields n p) (hy : y.size = fields n p)
    (hl : readInts (Role p) (Fin n) x = Matrix.of (entry N wl))
    (hr : readInts (Role p) (Fin n) y = Matrix.of (entry N wr)) :
    readInts (Role p) (Fin n) (sumImage (fields n p) x y) = Matrix.of (entry N w) := by
  ext i a
  let j := (index (Role p) (Fin n)) (i,a)
  have hi := ((index (Role p) (Fin n)) (i,a)).isLt
  have he : readInt (atWord x j) + readInt (atWord y j) = entry N w i a := by
    dsimp only [j]
    rw [at_pin hx,at_pin hy,hl,hr]
    exact ha i a
  have hb : |readInt (atWord x j) + readInt (atWord y j)| < ((2^outputBits n M p : ℕ) : ℤ) := by
    rw [he]
    exact entry_lt N hw i a
  simp only [readInts,Matrix.of_apply,sumImage,Array.getElem?_ofFn,dite_eq_left hi,
    Option.getD_some,Fin.eta]
  exact (read_sum _ _ hb).trans he

end DyadicRank.MomentSep
