import HasseCheckpointRuns
import HasseUnitPacketRun

/-! Count runs in a complete pass of one divided by one. There are
thirteen positive bands per successful row. The failed dispatch and
the preceding failed rewind share one run. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
open HasseVertexCoverFPT Replay.Batch Replay.Columns WidthPackets
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private theorem padding (w : ℕ) (pos : 0 < w) (s : WordRuns) :
    (List.replicate w 793).foldl WordRuns.one s = s.one 793 := by
  have sz : (strip w 793).1.size 0 = w := by simp [strip,Span.size,Span.val]
  have h := WordRuns.row [strip w 793] 0 s (by
    intro b mem
    rw [List.mem_singleton] at mem
    rw [mem,sz]
    exact pos)
  rw [expand,List.flatMap_singleton,sz] at h
  exact h

private def seen (n : ℕ) : WordRuns := ⟨some 6,some 5,n⟩

private theorem leading_runs (w n : ℕ) (pos : 0 < w) :
    (List.replicate (n+1) (unitRow w)).flatten.foldl WordRuns.one WordRuns.start =
      seen (13*(n+1)) := by
  induction n with
  | zero =>
    rw [List.replicate_succ,List.replicate_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
    simp only [unitRow,unitPair,List.foldl_append,padding w pos] <;> rfl
  | succ n ih =>
    rw [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.foldl_append,ih,Nat.mul_succ 13 (n+1)]
    simp only [unitRow,unitPair,List.foldl_append,padding w pos] <;> rfl

/-- Local arithmetic only, at every positive padding length. -/
theorem local_runs (w : ℕ) (pos : 0 < w) :
    (DivisionGaps.localWords (w+1)).foldl WordRuns.one WordRuns.start =
      ⟨some 6,some 5,13*(w+1)⟩ := by
  have pre : (List.replicate w (unitRow w)).flatten.foldl WordRuns.one WordRuns.start =
      seen (13*w) := by
    cases w with
    | zero => omega
    | succ n => exact leading_runs (n+1) n pos
  rw [DivisionGaps.localWords,unit_division,List.foldl_append,pre,Nat.mul_succ]
  simp only [unitLast,unitPair,List.foldl_append,padding w pos] <;> rfl

/-- Compare the same number with two checkpoints of the paired run.
Only acceptance at dispatch is needed, not intermediate row cuts. -/
theorem measured {I : Input} {s u : Active} {w : ℕ} (h : 3 ≤ w) (entry : Aligned I s)
    (pass : check w s = some u) (p q : Checkpoint I)
    (left : p.state.acc.steps = s.acc.steps+1) (right : q.state.acc.steps = u.acc.steps) :
    p.runSlice q = ⟨some 6,some 5,13*(w+1)⟩ := by
  obtain ⟨time,_⟩ := live h entry pass
  have lt : s.acc.steps < u.acc.steps := by rw [time,Div.ticks]; omega
  unfold check at pass
  obtain ⟨_,_,_,_,words⟩ := packet_slice entry pass
  rw [p.runSlice_eq q left right lt,words,time,Nat.add_sub_cancel_left,← duration w h,
    List.take_left,exact_words w h,local_runs w (by omega)]

/-- Scheduled lengths, independent of the execution of the bit tests. -/
theorem tranche_sizes :
    13*DivisionGaps.width = 30285852925867448 ∧
    DivisionGaps.total 24 = 9785398323473670 ∧
    DivisionGaps.total 24 - DivisionGaps.total 20 = 1630899720584935 ∧
    DivisionGaps.total 49 - DivisionGaps.total 24 = 10193123253683484 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
