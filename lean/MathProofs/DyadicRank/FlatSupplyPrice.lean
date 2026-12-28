import MathProofs.DyadicRank.FlatSupplyMove

/-! While the replacement grows, retain the old array. Once the
replacement is ready the streamed transfer needs only these two
arrays. This bound counts bit arrays, excluding control registers. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A B k m c s d y : ℕ} {a : Pool m c} {b : Memory A}

theorem move_probes (h : a.Fits) (hm : m ≤ s) (A d : ℕ) :
    (gateBill A m c s d).1+(m*(cursorWidth c+cursorWidth d)+2*a.pos m) ≤
      2*stop 0 m c+stop 0 s d := by
  have hc := h.bound
  have hs := Nat.mul_le_mul_right (cursorWidth d) hm
  have hg : (gateBill A m c s d).1 ≤ m*cursorWidth c := by
    unfold gateBill
    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _
  rw [Nat.mul_add m (cursorWidth c) (cursorWidth d)]
  unfold stop base
  omega

theorem migrate_price (hb : Sized b y) (h : Image k a b.data)
    (hm : m ≤ s) (hd : a.pos m ≤ d) (hz : stop 0 s d < 2^B) :
    let t := migrate B k m c s d b
    let v := stop 0 s d
    let g := gateBill A m c s d
    b.data.size + t.1.2.meter.peak ≤ 2*y+3*v ∧
      t.2.1 ≤ 2*stop 0 m c+v ∧ t.2.2 ≤ g.2+setup B 0 s d+(10*B+18)*v := by
  obtain ⟨_,hu,he,_⟩ := migrate_ok hb.toReady h hm hd hz
  dsimp only
  rw [he]
  exact ⟨Nat.add_le_add (hb.size.trans_le hb.high) hu.totals.2.2.2.2.2,
    move_probes h.fits hm _ _,Nat.add_le_add_left hu.bill_le _⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
