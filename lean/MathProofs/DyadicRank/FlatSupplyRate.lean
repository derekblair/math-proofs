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
variable {A y z t : ℕ} {b u : Memory A}

def bill (b : Memory A) := Growth.blockFee A 1 b.meter.requests b.meter

theorem Ready.balance (h : Ready b) :
    bill b + (A+3)*b.meter.requests = (5*A+9)*b.cap.val := by
  have he := Growth.block_balance A 1 b.meter.requests b.cap.val b.meter h.stats
  change bill b + _ = _ at he
  refine Nat.add_left_cancel (show (A+1)*b.meter.requests + _ =
    (A+1)*b.meter.requests + _ from ?_)
  calc
    _ = bill b + (2*A+3*1+1)*b.meter.requests := by ring
    _ = _ := he.trans (by ring)

theorem Sized.bill_le (h : Sized b y) : bill b ≤ (10*A+18)*y := by
  calc
    _ ≤ bill b + (A+3)*b.meter.requests := Nat.le_add_right _ _
    _ = (5*A+9)*b.cap.val := h.toReady.balance
    _ ≤ (5*A+9)*(2*y) := Nat.mul_le_mul_left _ h.high
    _ = _ := by ring

theorem Reached.increment (r : Reached b z u t) (h : Ready b) :
    bill u + (A+3)*(u.meter.requests-b.meter.requests) =
      bill b + (5*A+9)*(u.cap.val-b.cap.val) := by
  have hc := r.ext.space
  rw [h.size,r.ready.size] at hc
  have ht := congrArg (fun x => (A+3)*x) (Nat.add_sub_of_le r.requests)
  have hv := congrArg (fun x => (5*A+9)*x) (Nat.add_sub_of_le hc)
  simp only [Nat.mul_add] at ht hv
  have hb := h.balance
  have hu := r.ready.balance
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
