import MathProofs.DyadicRank.FlatOnlineRun

/-! A single command allowance in terms of the final capacities.
The allowance includes growth even on a hit. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {m c s d M C : ℕ}

theorem span_mono (hm : m ≤ M) (hc : c ≤ C) : stop 0 m c ≤ stop 0 M C :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul hm
    (Nat.clog_mono_right 2 (Nat.succ_le_succ hc))) 0) hc

theorem charge_le (hm : m ≤ M) (hc : c ≤ C) (hs : s ≤ M) (hd : d ≤ C) :
    charge m c s d ≤ charge M C M C := by
  have hy := span_mono hm hc
  have hz := span_mono hs hd
  have hw : width s d ≤ width M C := Nat.clog_mono_right 2 (Nat.succ_le_succ hz)
  have hj : cursorWidth s ≤ cursorWidth M := Nat.clog_mono_right 2 (Nat.succ_le_succ hs)
  have hu : cursorWidth d ≤ cursorWidth C := Nat.clog_mono_right 2 (Nat.succ_le_succ hd)
  dsimp only [charge,adaptLimit,setup,reserveFee,editLimit]
  gcongr

theorem charge_eq (m c : ℕ) :
    let z := stop 0 m c
    let A := width m c
    charge m c m c = (20*A+27)*z+setup A 0 m c+editLimit m c := by
  dsimp only [charge,adaptLimit]
  ring

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
