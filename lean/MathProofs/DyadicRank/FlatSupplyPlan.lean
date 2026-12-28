import MathProofs.DyadicRank.FlatSupplyTrace

/-! The least successful width is attained even with the transient
overlap of two separately addressed blocks. The planner is the earlier
reference sizing pass, whose implementation cost remains separate. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
theorem execute_iff (A k m c : ℕ) (ops : List Op) :
    (execute A k m c ops).1.1 = true ↔
      (reserve A k m c).1 ≠ none ∧ accepts (boot m c).1 ops := by
  by_cases hs : stop k m c < 2^A
  · have hr : (reserve A k m c).1 ≠ none := by
      unfold stop base at hs
      rw [reserve_eq,ite_eq_left hs]
      exact fun e => by cases e
    rw [and_iff_right hr]
    exact (execute_spec hs ops).1
  · rw [execute_reject (le_of_not_gt hs)]
    unfold stop base at hs
    simp [reserve_eq,hs]

theorem execute_width (A k : ℕ) (ops : List Op) :
    (∃ m c, (execute A k m c ops).1.1 = true) ↔ positive ops ∧ cursorWidth
      (k+(need start ops).1*cursorWidth (need start ops).2+(need start ops).2) ≤ A := by
  simp only [execute_iff]
  exact trace_width A k ops

def planned (k : ℕ) (ops : List Op) :=
  let z := need start ops
  execute (cursorWidth (stop k z.1 z.2)) k z.1 z.2 ops

theorem planned_spec (k : ℕ) (ops : List Op) :
    let z := need start ops
    let y := stop k z.1 z.2
    let t := planned k ops
    (t.1.1 = true ↔ positive ops) ∧ t.1.2.data.size+1 = 2^cursorWidth y ∧
      t.1.2.meter.peak ≤ 3*y ∧ Image k (run (boot z.1 z.2).1 ops) t.1.2.data := by
  let z := need start ops
  obtain ⟨ha,h,hi,_⟩ := execute_spec (Packed.vertex_fit (stop k z.1 z.2)) ops
  refine ⟨ha.trans ?_,h.totals.1,h.totals.2.2.2.2.2,hi⟩
  exact (capacity_iff _ _ ops).trans (by simp [z])

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
