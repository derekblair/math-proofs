import MathProofs.DyadicRank.MomentTailBase
import MathProofs.DyadicRank.MomentTailWindow

/-! Separate the raw list, vertex and one-time coefficients. Taking
the constant term at zero keeps the original digit parameters for
the screen, frame width, prime requests and output cursor. -/
noncomputable section
namespace DyadicRank.MomentTail
open Batch (bits)
open Sieve.Pinned
open MomentWidth (residue trials accumulator port screening dense)
open MomentGrid (rankScale scale_pos)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (copyRate)
open Cache.Slots.Deferred.Direct (pinEach)

def arcPrice (h : ℕ) := (3*(h+1)+1)+(h+4)

def vertexPrice (h u p : ℕ) :=
  let b := residue h u (bits p)
  let t := trials h u p
  let k := accumulator h u (bits p) p
  let l := port h p
  (3*(h+1)+1) + (h+2) + (h+6) + screening h u (bits p) p +
    t*(2*(2+p)*transfer (registers h p) b) +
    (2+p)*(t*pointFee h u p + pinEach b k t + copyRate l l (t+1))

def oncePrice (h u p : ℕ) := basePrice 0 0 h u p

set_option maxHeartbeats 800000 in
theorem base_rows (n e h u p : ℕ) :
    basePrice n e h u p = e*arcPrice h + n*vertexPrice h u p + oncePrice h u p := by
  dsimp only [oncePrice,basePrice,scanBase,recoveryPrice,startFee,cells,dense,
    arcPrice,vertexPrice]
  ring

def rankPrice (n e h u r p : ℕ) :=
  e*r*(arcPrice h + 2*walkPrice h u p) +
    n*rankScale r p*(vertexPrice h u p + walkPrice h u p) + oncePrice h u p

theorem rank_bound (n e h u : ℕ) {r p W z : ℕ} (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hw : W ≤ window n e r p + z) :
    basePrice n e h u p + W*walkPrice h u p ≤ rankPrice n e h u r p + z*walkPrice h u p := by
  have he := Nat.mul_le_mul_right (arcPrice h) (Nat.le_mul_of_pos_right e hr)
  have hn := Nat.mul_le_mul_right (vertexPrice h u p) (Nat.le_mul_of_pos_right n (scale_pos hr hp))
  rw [base_rows]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add he hn) _)
    (Nat.mul_le_mul_right _ hw)).trans_eq ?_
  unfold window rankPrice
  ring

end DyadicRank.MomentTail
