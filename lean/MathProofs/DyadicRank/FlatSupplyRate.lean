import MathProofs.DyadicRank.FlatSupplySpace
import MathProofs.DyadicRank.GrowthRates

/-! Include growth comparisons except for the final sentinel, and
pay the replacement, fill and retiring copy fees of the block schedule.
The meter is cumulative over the lifetime of the memory. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A y : ℕ} {b : Memory A}

def block (b : Memory A) := Growth.blockFee A 1 b.meter.requests b.meter

theorem Ready.block_balance (h : Ready b) :
    block b + (A+3)*b.meter.requests = (5*A+9)*b.cap.val := by
  have he := Growth.block_balance A 1 b.meter.requests b.cap.val b.meter h.stats
  change block b + _ = _ at he
  have eq : (A+1)*b.meter.requests + (block b + (A+3)*b.meter.requests) =
      (A+1)*b.meter.requests + (5*A+9)*b.cap.val := by
    calc
      _ = block b + (2*A+3*1+1)*b.meter.requests := by ring
      _ = _ := he.trans (by ring)
  exact Nat.add_left_cancel eq

def bill (b : Memory A) :=
  block b + (2*A+1)*b.meter.fills + (4*A+2)*b.meter.requests

theorem fill_price (A x : ℕ) :
    fillFee A 1 x = x*Cache.Slots.transfer A 1 + (2*A+1)*x + (4*A+2) := by
  rw [fillFee_eq,Cache.Slots.transfer]
  ring

theorem Ready.balance (h : Ready b) :
    bill b + 2*b.meter.requests = (9*A+11)*b.cap.val + A*b.meter.requests := by
  calc
    _ = (block b+(A+3)*b.meter.requests) +
        (2*A+1)*(b.meter.fills+b.meter.requests) + A*b.meter.requests := by
      unfold bill
      ring
    _ = _ := by rw [h.block_balance,h.stats.initialized]; ring

theorem Sized.bill_le (h : Sized b y) : bill b ≤ (20*A+22)*y := by
  have hj : b.meter.requests ≤ b.cap.val := by have := h.stats.moved; omega
  calc
    _ ≤ bill b + 2*b.meter.requests := Nat.le_add_right _ _
    _ = (9*A+11)*b.cap.val + A*b.meter.requests := h.toReady.balance
    _ ≤ (9*A+11)*(2*y) + A*(2*y) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h.high) (Nat.mul_le_mul_left _ (hj.trans h.high))
    _ = _ := by ring

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
