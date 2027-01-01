import HasseEventHalt

/-! The same counter crosses all cuts of the paired computation. At
halt it gives the result of observing the original code one edge at
a time, including the edge whose destination has no label. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def countRuns : PairedWatch WordRuns :=
  fun s c d => s.one (Replay.Actions.edgeStamp pairedCode (c,d))

variable {I : Input} {keep : ℕ → Bool}

theorem Recorder.runs_prefix (p : Recorder I keep) :
    p.state.acc.runs = ((allCodes I).take p.state.acc.steps).foldl WordRuns.one WordRuns.start :=
  p.valid.path.counts.runs_prefix

theorem runs_halt {s : Active} (h : Aligned I s) (halt : s.pc = none) :
    s.acc.runs = (walkPaired I countRuns WordRuns.start).1.2 := by
  have cut := h.counts.runs_prefix
  have time := (h.counts.done halt).2.1
  rw [time,List.take_of_length_le le_rfl,List.foldl_map] at cut
  rw [← paired_log_fold I countRuns WordRuns.start]
  exact cut

theorem Recorder.finish_runs (p : Recorder I keep) :
    p.finish.1.acc.runs = (walkPaired I countRuns WordRuns.start).1.2 := by
  let c := p.checkpoint
  let n := (pairedLog I).length
  let r := c.observe n
  have halt : r.1.state.pc = none := by
    apply r.1.valid.halt_iff.mpr
    have time := (c.observe_spec n).1
    rw [← (paired_log I).2,min_eq_right (Nat.le_add_left _ _)] at time
    exact time
  change (directRest I Checkpoint.collect c.state c.valid []).1.acc.runs = _
  rw [direct_rest_eq I Checkpoint.collect c.state c.valid [] n halt]
  exact runs_halt r.1.valid halt

end HasseCounting.Stack.SampleSweep.Segment.Witness
