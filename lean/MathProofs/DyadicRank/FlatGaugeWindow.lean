import MathProofs.DyadicRank.FlatGaugePrefix

/-! The usable prefix is the largest satisfying both independent
inequalities. Setup now costs at most nine times its length plus
two, even when the actual length is arbitrarily large. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {ops : List Op} {w : ℕ}

theorem scout_bound (a s : List Unit) : (scout a s []).2 ≤ 9*usable a s+2 := by
  have hc := (scout_eq a s).2
  unfold usable
  by_cases ha : s.length < 2^a.length
  · have hm : (measure a s).2 = (sweep s).2 := congrArg Prod.snd (measure_ok a s ha)
    rw [hm] at hc
    have hp := (port_eq s).2.2
    omega
  · have hp := (measure_full a s (le_of_not_gt ha)).2
    omega

theorem runPrefix_iff (a s : List Unit) (prior : ℕ) (ho : positive ops) :
    (runPrefix a s prior ops).1.1 = true ↔
      footprint ops ≤ s.length ∧ cursorWidth (footprint ops) ≤ a.length := by
  rw [runPrefix_eq,← usable_iff]
  exact limited_iff (Packed.vertex_fit (usable a s)) ho

theorem runPrefix_checkout (a s : List Unit) (prior : ℕ) (hw : 0 < w) (x : Word w)
    (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    let d := (runPrefix a s prior (.put w x :: ops)).1.2
    (checkout d.slots d.bits d.tape 0 w).1.1 = some x ↔
      cursorWidth w+w ≤ s.length ∧ cursorWidth (cursorWidth w+w) ≤ a.length := by
  rw [runPrefix_eq,← usable_iff]
  exact limited_checkout (Packed.vertex_fit (usable a s)) hw x ho hi

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
