import HasseStepTranscript
import HasseHeaderWalk

/-! Entire execution of the original paired controller from the
encoded input. Only the local step relation defines admissible logs. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev PairedEdge := Replay.Edge Bus (Label pairedBody.Lbl)

def pairedLog (I : Input) : List PairedEdge :=
  (walkPaired I Replay.recordEdge []).1.2.reverse

def entryLog (I : Input) : List PairedEdge :=
  (walkEntry I Replay.recordEdge []).1.2.reverse

private theorem sparse_run (I : Input) :
    Trace pairedCode (some .header) (Replay.store (Replay.initial Private (encodeInput I)))
      none (slots [] [] [] (encodeCount (count I))) (pairedTicks I) := by
  rw [Replay.initial_eq]
  exact paired_exact I

theorem paired_log (I : Input) :
    Replay.Linked pairedCode (cfg (some .header) (slots (encodeInput I) [] [] []))
      (pairedLog I) (cfg none (slots [] [] [] (encodeCount (count I)))) ∧
    (pairedLog I).length = pairedTicks I := by
  rw [← Replay.initial_eq (K := Private)]
  exact Replay.transcript_spec (sparse_run I)

/-- In particular, an omitted or duplicated edge cannot pass the
local test, even if the final configuration was supplied separately. -/
theorem paired_log_iff (I : Input) (es : List PairedEdge) (s : Store Bus) :
    Replay.Linked pairedCode (cfg (some .header) (slots (encodeInput I) [] [] []))
      es (cfg none s) ↔
    es = pairedLog I ∧ s = slots [] [] [] (encodeCount (count I)) := by
  constructor
  · intro ok
    obtain ⟨eq, last⟩ := ok.unique (paired_log I).1 rfl rfl
    exact ⟨eq, congrArg (fun c => c.stk) last⟩
  · rintro ⟨rfl, rfl⟩
    exact (paired_log I).1

theorem paired_log_fold {A : Type} (I : Input) (f : PairedWatch A) (a : A) :
    (pairedLog I).foldl (fun b e => f b e.1 e.2) a = (walkPaired I f a).1.2 :=
  Replay.transcript_fold (sparse_run I) f a

/-- Splitting at the first accepted tuple loses no observations.
There is no assumption on the index or the number of later calls. -/
theorem paired_log_entry (I : Input) :
    ∃ pre : List PairedEdge,
      Replay.Linked pairedCode (cfg (some .header) (slots (encodeInput I) [] [] []))
        pre (cfg (some pairedSite.beginAt) (before I (firstCut I))) ∧
      pairedLog I = pre ++ entryLog I := by
  obtain ⟨_, _, front, tail⟩ := first_suffix I
  rw [← Replay.initial_eq (K := Private)] at front
  obtain ⟨pre, _, links, split⟩ := Replay.transcript_split front tail
  rw [Replay.initial_eq, callCells_eq] at links
  exact ⟨pre, links, split⟩

end HasseCounting.Stack.SampleSweep.Segment
