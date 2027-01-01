import HassePairedStream
import HassePairedSlice

/-! Exactly one address for each original step. Equality compares
the two full configurations. Source uniqueness follows by comparing
the lengths of the deterministic suffixes, including a possible
empty suffix at the halt. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem restore_cursor (I : Input) (j : ℕ) :
    restoreAt (pairedBlocks I) j = cursorEdge (locate I j) := by
  rw [restore_at]
  exact (locate_spec I j).log

theorem frame_distinct (I : Input) {i j : ℕ} (hi : i ≤ pairedTicks I)
    (hj : j ≤ pairedTicks I) (eq : frameAt I i = frameAt I j) : i = j := by
  have suffix (k : ℕ) (hk : k ≤ pairedTicks I) :
      Replay.Linked pairedCode (frameAt I k) (pairedSlice I k (pairedTicks I - k))
        (cfg none (slots [] [] [] (encodeCount (count I)))) := by
    have tail := slice_linked I k (pairedTicks I - k) (by omega)
    rw [Nat.add_sub_of_le hk, (full_path I).2.2.1] at tail
    exact tail
  have left := suffix i hi
  rw [eq] at left
  have len := congrArg List.length (left.unique (suffix j hj) rfl rfl).1
  simp only [pairedSlice, List.length_map, List.length_range] at len
  omega

theorem restore_frame (I : Input) {j : ℕ} (lt : j < pairedTicks I) :
    restoreAt (pairedBlocks I) j = some (frameAt I j, frameAt I (j+1)) := by
  have all := paired_log_slice I (pairedTicks I) 0 (by omega)
  have empty (k : ℕ) : pairedSlice I k 0 = [] := rfl
  simp only [Nat.add_zero, Nat.sub_self, empty, List.append_nil] at all
  rw [restore_at, all, pairedSlice, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using lt), List.getElem_range, Option.map_some]
  simp only [Nat.zero_add]

/-- The decoder reaches each original transition exactly once.
An arbitrary successful lookup also gives both adjoining frames. -/
theorem restore_once (I : Input) (e : PairedEdge) (mem : e ∈ pairedLog I) :
    ∃! j, restoreAt (pairedBlocks I) j = some e := by
  obtain ⟨j, hj, hit⟩ := List.mem_iff_getElem.mp mem
  have first : restoreAt (pairedBlocks I) j = some e := by
    rw [restore_at, List.getElem?_eq_getElem hj, hit]
  clear hit
  refine ⟨j, first, ?_⟩
  intro i other
  have hi : i < (pairedLog I).length := by
    rw [restore_at] at other
    exact (List.getElem?_eq_some_iff.mp other).1
  rw [(paired_log I).2] at hi hj
  rw [restore_frame I hi] at other
  rw [restore_frame I hj] at first
  exact frame_distinct I hi.le hj.le (congrArg Prod.fst (Option.some.inj (other.trans first.symm)))

end HasseCounting.Stack.SampleSweep.Segment
