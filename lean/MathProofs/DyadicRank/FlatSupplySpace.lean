import MathProofs.DyadicRank.FlatSupplyReach

/-! Keep a high water mark in the specification only. Reuse after a
return and edits to the current memory do not reset the growth meter. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A z y t : ℕ} {b u : Memory A}

def empty (A : ℕ) : Memory A := Growth.start (Word 1) A

structure Sized (b : Memory A) (y : ℕ) : Prop extends Ready b where
  low : y ≤ b.cap.val
  high : b.cap.val ≤ 2*y

theorem empty_sized (A : ℕ) : Sized (empty A) 0 := by
  have h := Growth.start_holds (Word 1) A
  exact ⟨⟨h.size,h.stats⟩,h.live,h.bound⟩

theorem Reached.sized (r : Reached b z u t) (h : Sized b y) :
    Sized u (max y z) := by
  have hl := r.ext.space
  rw [h.size,r.ready.size] at hl
  exact ⟨r.ready,max_le (h.low.trans hl) r.fits,r.bound.trans
    (max_le (h.high.trans (Nat.mul_le_mul_left 2 (le_max_left _ _)))
      (Nat.mul_le_mul_left 2 (le_max_right _ _)))⟩

theorem Sized.totals (h : Sized b y) :
    b.data.size+1 = 2^cursorWidth y ∧ b.meter.requests = cursorWidth y ∧
      b.meter.copies+b.meter.requests = b.data.size ∧
      b.meter.fills+b.meter.requests = 2*b.data.size ∧
      b.meter.peak = b.data.size+b.data.size/2 ∧ b.meter.peak ≤ 3*y := by
  have he : b.meter.requests = cursorWidth y := h.stats.requests h.low h.high
  rw [h.size]
  refine ⟨h.stats.power.trans (congrArg (fun j => 2^j) he),he,h.stats.moved,
    h.stats.initialized,h.stats.overlap,?_⟩
  rw [h.stats.overlap]
  have := h.high
  omega

theorem Sized.update (h : Sized b y) (v : Bank) (hv : v.size = b.data.size) :
    Sized {b with data := v} y :=
  ⟨⟨hv.trans h.size,h.stats⟩,h.low,h.high⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
