import MathProofs.DyadicRank.FlatSupplyRate

/-! A comparison between two consecutive high water marks. Keep
the final capacity test separate, including on a hit. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A z t : ℕ} {b u : Memory A}

theorem Reached.increment (r : Reached b z u t) (h : Ready b) :
    let j := u.meter.requests-b.meter.requests
    bill u + 2*j = bill b + (9*A+11)*(u.cap.val-b.cap.val) + A*j := by
  have hc := r.ext.space
  rw [h.size,r.ready.size] at hc
  have ht := congrArg (fun x => A*x) (Nat.add_sub_of_le r.requests)
  have hv := congrArg (fun x => (9*A+11)*x) (Nat.add_sub_of_le hc)
  simp only [Nat.mul_add] at ht hv
  have hb := h.balance
  have hu := r.ready.balance
  have hr := r.requests
  omega

theorem Reached.mono (r : Reached b z u t) (h : Ready b) : bill b ≤ bill u := by
  have he := r.increment h
  have hc := r.ext.space
  rw [h.size,r.ready.size] at hc
  have hp := Nat.mul_le_mul_right (u.cap.val-b.cap.val) (show 4 ≤ 9*A+11 by omega)
  by_cases hj : u.meter.requests ≤ b.meter.requests
  · omega
  have hd : 2^(b.meter.requests+1) ≤ 2^u.meter.requests :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ,← r.ready.stats.power,← h.stats.power] at hd
  have hm := r.ready.stats.moved
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
