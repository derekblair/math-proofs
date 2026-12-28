import HassePairedCursor
import HasseStepSelect

/-! Query the complete single-step observation by its zero-based
header-relative index. Only proven checkpoints may change the origin
of the local scan. In particular there are no gaps in the index domain. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def drainBoundary (n : ℕ) :=
  antichainInterpolation n - (n+49+1) + entryDistance n

def drainLabel := pairedInterpolation.lastEntry pairedSite.addr pairedSite.next

theorem drain_boundary (I : Input) (h : (Exec.core I).length = 0) :
    Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      (some drainLabel) (Replay.store (drainCells I ⟨0,0,0⟩ (I.n+49))) (drainBoundary I.n) := by
  let d : Cut := ⟨0,0,0⟩
  have mem : d.index ∈ Loop.indices I := by rw [zero_indices I h]; exact List.mem_cons_self
  rw [Loop.indices, List.mem_filter, List.mem_range] at mem
  have valid : Valid I d := mem
  have marks : I.n+49 = (Reader.retained I).length := by
    rw [← Reader.tableNodes_eq, h, Reader.zero_node_count] <;> rfl
  have front := (interpolation_drain I d valid).reach pairedSite.placed _ marks.le
  rw [← drainCells_eq I d (I.n+49), literalCost_eq (empty_clock I h) valid,
    zero_interpolation I h, antichain_interpolation] at front
  exact (first_entry I h).append front

def fromHeader (I : Input) (j : ℕ) : Cursor :=
  sparseCursor (some .header) (Replay.initial Private (encodeInput I)) j

private theorem from_header (I : Input) (j : ℕ) : Located I j (fromHeader I j) := by
  have start : Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      (some .header) (Replay.store (Replay.initial Private (encodeInput I))) 0 := by
    rw [Replay.initial_eq]
    exact .refl
  exact sparse_cursor start j

/-- The result is a compact source configuration. Issuing the
instruction there gives the destination without unpacking any stack. -/
def locate (I : Input) (j : ℕ) : Cursor :=
  if (Exec.core I).length = 0 then
    if drainBoundary I.n ≤ j then
      sparseCursor (some drainLabel) (drainCells I ⟨0,0,0⟩ (I.n+49)) (j - drainBoundary I.n)
    else if recordBoundary I.n ≤ j then
      let i := min (j - recordBoundary I.n) (Reader.pairWidth 0 I.n)
      recordWindow I i (j - (recordBoundary I.n + i))
    else fromHeader I j
  else fromHeader I j

theorem locate_spec (I : Input) (j : ℕ) : Located I j (locate I j) := by
  unfold locate
  split
  · rename_i h
    split
    · rename_i le
      have run := sparse_cursor (drain_boundary I h) (j - drainBoundary I.n)
      rw [Nat.sub_add_cancel le] at run
      exact run
    · split
      · rename_i le
        let i := min (j - recordBoundary I.n) (Reader.pairWidth 0 I.n)
        have small : i ≤ j - recordBoundary I.n := min_le_left _ _
        have run := packed_cursor I h i (min_le_right _ _) (j - (recordBoundary I.n + i))
        rw [Nat.sub_add_cancel (by omega : recordBoundary I.n + i ≤ j)] at run
        exact run
      · exact from_header I j
  · exact from_header I j

/-- Exact online observer, including a queried halt edge or a miss
at and beyond the end. The caller need not supply a clock or a log. -/
theorem locate_walk (I : Input) (j : ℕ) :
    let r := watchOne I j
    r.1.1 = pairedTicks I ∧ r.1.2.2 = cursorEdge (locate I j) ∧
      (r.1.2.2 = none ↔ pairedTicks I ≤ j) ∧ r.2.1 = none ∧
      Replay.store r.2.2 = slots [] [] [] (encodeCount (count I)) := by
  obtain ⟨time, saved, halt, final⟩ := watch_one I j
  refine ⟨time, saved.trans (locate_spec I j).log, ?_, halt, final⟩
  rw [saved, ← (paired_log I).2]
  constructor
  · intro miss
    by_contra! lt
    rw [List.getElem?_eq_getElem lt] at miss
    contradiction
  · exact List.getElem?_eq_none

end HasseCounting.Stack.SampleSweep.Segment
