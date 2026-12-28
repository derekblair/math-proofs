import MathProofs.DyadicRank.MomentJointSumStream
import MathProofs.DyadicRank.MomentJointSumRadius
import MathProofs.DyadicRank.MomentSplicePin

/-! At the common slot of two signed arrays the true sum is
the original pin. Only that value must lie in the output range. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Arena (Word)
open Cache (index readInt readInts)
open Cache.Slots.Deferred.Direct (outputBits)
open MomentSplice (fields atWord)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p b M : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool} {w : Rows n p}

theorem at_pin {x : Array (Word (b+1))} (hx : x.size = fields n p)
    (i : Role p) (a : Fin n) :
    readInt (atWord x ((index (Role p) (Fin n)) (i,a))) = readInts (Role p) (Fin n) x i a := by
  have hi := ((index (Role p) (Fin n)) (i,a)).isLt.trans_eq hx.symm
  simp only [atWord,readInts,Matrix.of_apply,Array.getElem?_eq_getElem hi,Option.getD_some]

theorem sum_pins (hc : Closed N u f) (hp : 2 ≤ p) (hw : ∀ j, small M (w j))
    {x y : Array (Word (outputBits n M p+1))} (hx : x.size = fields n p) (hy : y.size = fields n p)
    (hl : readInts (Role p) (Fin n) x = Matrix.of (entry (part N u f false) w))
    (hr : readInts (Role p) (Fin n) y = Matrix.of (entry (part N u f true) w)) :
    readInts (Role p) (Fin n) (sumImage (fields n p) x y) = Matrix.of (entry N w) := by
  ext i a
  let j := (index (Role p) (Fin n)) (i,a)
  have hi := ((index (Role p) (Fin n)) (i,a)).isLt
  have he : readInt (atWord x j) + readInt (atWord y j) = entry N w i a := by
    dsimp only [j]
    rw [at_pin hx,at_pin hy,hl,hr]
    exact entry_eq hc hp w i a
  have hb : |readInt (atWord x j) + readInt (atWord y j)| < ((2^outputBits n M p : ℕ) : ℤ) := by
    rw [he]
    exact entry_lt N hw i a
  simp only [readInts,Matrix.of_apply,sumImage,Array.getElem?_ofFn,dite_eq_left hi,
    Option.getD_some,Fin.eta]
  exact (read_sum _ _ hb).trans he

end DyadicRank.MomentJoint
