import HasseEventScan
import HassePairedCuts

/-! Interleave whole literal windows and selective single stepping.
The checkpoint holds the current program counter, all live stacks and
counts, and the selected positions and words in reverse order. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

structure Recorder (I : Input) (keep : ℕ → Bool) where
  state : Active
  rev : Events
  valid : Replay.Batch.Tracks pairedCode (pairedLog I) (slots [] [] [] (encodeCount (count I))) keep state rev

namespace Recorder
variable {I : Input} {keep : ℕ → Bool}

def start (I : Input) (keep : ℕ → Bool) : Recorder I keep :=
  ⟨origin I,[],aligned_start I,rfl⟩

def checkpoint (p : Recorder I keep) : Checkpoint I := ⟨p.state,p.valid.path⟩

def seek (p : Recorder I keep) (depth gap : ℕ) : Recorder I keep :=
  let r := monitor pairedCode pairedMatch depth keep gap p.state p.rev
  ⟨r.1,r.2,(p.valid.monitor pairedMatch depth gap).1⟩

theorem seek_time (p : Recorder I keep) (depth gap : ℕ) :
    (p.seek depth gap).state.acc.steps = min (p.state.acc.steps+gap) (pairedTicks I) := by
  rw [← (paired_log I).2]
  exact (p.valid.monitor pairedMatch depth gap).2

theorem recorded (p : Recorder I keep) :
    p.rev.reverse = Replay.Batch.marked keep 0 ((walkPaired I capture []).1.2.reverse.take p.state.acc.steps) := by
  rw [(capture_all I).1]
  exact p.valid.prefix

theorem remainder (p : Recorder I keep) :
    p.rev.reverse ++ Replay.Batch.marked keep p.state.acc.steps ((allCodes I).drop p.state.acc.steps) =
      Replay.Batch.marked keep 0 (allCodes I) := by
  have eq := p.valid.order
  simp only [allCodes,codes,List.map_drop] at eq ⊢
  exact eq

private theorem extend (p : Recorder I keep) (len : ℕ) :
    let r := p.checkpoint.observe len
    let zs := Replay.Batch.marked keep p.state.acc.steps r.2
    Replay.Batch.Tracks pairedCode (pairedLog I) (slots [] [] [] (encodeCount (count I)))
      keep r.1.state (zs.reverse ++ p.rev) := by
  let r := p.checkpoint.observe len
  have spec := p.checkpoint.observe_spec len
  have time : r.1.state.acc.steps = min (p.state.acc.steps+len) (pairedTicks I) := spec.1
  have words : r.2 = ((allCodes I).drop p.state.acc.steps).take len := spec.2
  have le : p.state.acc.steps ≤ pairedTicks I :=
    p.valid.path.le.trans_eq (paired_log I).2
  have size : p.state.acc.steps + r.2.length = r.1.state.acc.steps := by
    rw [words,List.length_take,List.length_drop,(capture_all I).2,time]
    omega
  have split : (allCodes I).drop p.state.acc.steps =
      r.2 ++ (allCodes I).drop r.1.state.acc.steps := by
    have tail : (allCodes I).drop r.1.state.acc.steps =
        (allCodes I).drop (p.state.acc.steps+len) := by
      rw [time]
      rcases le_total (p.state.acc.steps+len) (pairedTicks I) with fits | pastHalt
      · rw [min_eq_left fits]
      · rw [min_eq_right pastHalt,List.drop_eq_nil_of_le (capture_all I).2.le,
          List.drop_eq_nil_of_le ((capture_all I).2.le.trans pastHalt)]
    rw [words,tail,← List.drop_drop,List.take_append_drop]
  have eq := p.remainder
  rw [split,marked_append,size] at eq
  refine ⟨r.1.valid,?_⟩
  rw [List.reverse_append,List.reverse_reverse,List.append_assoc]
  simp only [allCodes,codes,List.map_drop] at eq ⊢
  exact eq

def observe (p : Recorder I keep) (len : ℕ) : Recorder I keep × List ℕ :=
  let r := p.checkpoint.observe len
  let zs := Replay.Batch.marked keep p.state.acc.steps r.2
  (⟨r.1.state,zs.reverse ++ p.rev,p.extend len⟩,r.2)

theorem observe_spec (p : Recorder I keep) (len : ℕ) :
    let r := p.observe len
    r.1.state.acc.steps = min (p.state.acc.steps+len) (pairedTicks I) ∧
      r.2 = ((allCodes I).drop p.state.acc.steps).take len :=
  p.checkpoint.observe_spec len

end Recorder
end HasseCounting.Stack.SampleSweep.Segment.Witness
