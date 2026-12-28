import HassePairedRestore
import HasseStepStream

/-! A left inverse for the entire projected execution, including the
private step sequence. The decoder has no input parameter beyond the
blocks themselves and needs no intermediate list of events. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Replay.Projection
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {A : Type}

def streamBlocks (bs : Blocks Event) (f : PairedWatch A) (a : A) :=
  match restoreAt bs 0 with
  | none => none
  | some first =>
    Replay.Restore.consume (Replay.Restore.accept pairedCode directEdge f) bs
      (some (a, Replay.Restore.save first.1))

private theorem first_saved (I : Input) :
    ∃ e, restoreAt (pairedBlocks I) 0 = some e ∧
      e.1 = cfg (some .header) (slots (encodeInput I) [] [] []) := by
  rw [restore_at]
  have links := (paired_log I).1
  cases he : pairedLog I with
  | nil =>
    rw [he] at links
    change cfg (some .header) (slots (encodeInput I) [] [] []) =
      cfg none (slots [] [] [] (encodeCount (count I))) at links
    cases links
  | cons e es =>
    rw [he] at links
    exact ⟨e, rfl, links.1⟩

/-- All observation functions, including functions which inspect
private words and distinguish order, see exactly the original walk. -/
theorem stream_blocks (I : Input) (f : PairedWatch A) (a : A) :
    ∃ w, streamBlocks (pairedBlocks I) f a = some ((walkPaired I f a).1.2, w) ∧
      w.current = cfg none (slots [] [] [] (encodeCount (count I))) := by
  obtain ⟨e, first, start⟩ := first_saved I
  obtain ⟨w, last, eq⟩ := Replay.Restore.consume_linked pairedCode directEdge f
    observeEdge direct_edge (paired_log I).1 (paired_blocks I).1 a
    (Replay.Restore.save e.1) ((Replay.Restore.save_current e.1).trans start)
  rw [paired_log_fold] at eq
  refine ⟨w, ?_, last⟩
  rw [streamBlocks, first]
  exact eq

def restoreLog (bs : Blocks Event) : Option (List PairedEdge) :=
  (streamBlocks bs Replay.recordEdge []).map fun r => r.1.reverse

theorem restore_log (I : Input) : restoreLog (pairedBlocks I) = some (pairedLog I) := by
  obtain ⟨w, eq, _⟩ := stream_blocks I Replay.recordEdge []
  rw [restoreLog, eq] <;> rfl

/-- The stored object has 160 entries. Its expansion, if executed,
would issue all hidden instructions and return the full log. -/
theorem restore_zero :
    let I := Points.antichain 0
    (pairedBlocks I).length = 160 ∧ restoreLog (pairedBlocks I) = some (pairedLog I) ∧
      (pairedLog I).length = 54806021878359603266699481585837885 ∧
      Replay.Linked pairedCode (cfg (some .header) (slots (encodeInput I) [] [] []))
        (pairedLog I) (cfg none (slots [] [] [] (encodeCount 1))) := by
  let I := Points.antichain 0
  have links := (paired_log I).1
  have h := (emptyCore_iff I).mpr (Points.antichain_cover 0)
  rw [emptyCore_count I h] at links
  exact ⟨paired_blocks_zero.1, restore_log I, (paired_log I).2.trans
    ((paired_minimum I).2.mpr rfl), links⟩

end HasseCounting.Stack.SampleSweep.Segment
