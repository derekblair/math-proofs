import HasseStepRestore
import HassePairedProjection

/-! Recover both configurations, including all private stacks, using
only the saved projection and the fixed original compiled program. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Replay.Projection
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def directEdge : Event → Option PairedEdge
  | .direct e => some e
  | .inside _ _ _ => none

theorem direct_edge (e : PairedEdge) :
    directEdge (observeEdge e) = some e ∨ directEdge (observeEdge e) = none := by
  unfold observeEdge
  cases e.1.l.bind pairedSite.read with
  | none => exact .inl rfl
  | some => exact .inr rfl

def restoreAt (bs : Blocks Event) (j : ℕ) : Option PairedEdge :=
  Replay.Restore.seek pairedCode directEdge bs j (none, 0)

/-- Later calls can start at their own saved entry, skipping the
private computations of earlier calls. There is no extra input
encoding, schedule or restart state on the left. -/
theorem restore_at (I : Input) (j : ℕ) :
    restoreAt (pairedBlocks I) j = (pairedLog I)[j]? :=
  Replay.Restore.seek_eq pairedCode directEdge observeEdge direct_edge
    (paired_log I).1 (paired_blocks I).1 (none, 0) (.inr (fun _ => rfl)) j

theorem restore_watch (I : Input) (j : ℕ) :
    restoreAt (pairedBlocks I) j = (watchOne I j).1.2.2 ∧
      (restoreAt (pairedBlocks I) j = none ↔ pairedTicks I ≤ j) := by
  rw [restore_at, (watch_one I j).2.1, List.getElem?_eq_none_iff, (paired_log I).2]
  exact ⟨rfl, Iff.rfl⟩

/-- For fixed compiled code these observations distinguish entire
executions, even if the private instructions were hidden. -/
theorem paired_blocks_injective_log (I J : Input) (eq : pairedBlocks I = pairedBlocks J) :
    pairedLog I = pairedLog J := by
  apply List.ext_getElem?
  intro j
  rw [← restore_at, ← restore_at, eq]

end HasseCounting.Stack.SampleSweep.Segment
