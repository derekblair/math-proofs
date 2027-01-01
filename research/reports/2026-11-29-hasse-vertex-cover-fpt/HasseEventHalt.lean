import HassePairedEvents

/-! Full ordered observations through the first halt, including a literal
suffix of arbitrary length. No expected event count or positions occur
in the execution or the correctness statement. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {keep : ℕ → Bool}

def finish (p : Recorder I keep) : Active × List ℕ × Events :=
  let r := p.checkpoint.ending
  (r.1,r.2,p.rev.reverse ++ Replay.Batch.marked keep p.state.acc.steps r.2)

theorem finish_spec (p : Recorder I keep) :
    let r := p.finish
    r.1.pc = none ∧ memory r.1.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      r.1.acc.steps = pairedTicks I ∧
      (∀ z, r.1.acc.hits z = ((allCodes I).filter (· == z)).length) ∧
      r.2.1 = (allCodes I).drop p.state.acc.steps ∧
      r.2.2 = Replay.Batch.marked keep 0 (walkPaired I capture []).1.2.reverse := by
  obtain ⟨halt,last,time,hits,words⟩ := p.checkpoint.ending_spec
  refine ⟨halt,last,time,hits,words,?_⟩
  change p.rev.reverse ++ Replay.Batch.marked keep p.state.acc.steps p.checkpoint.ending.2 = _
  rw [words,(capture_all I).1]
  exact p.remainder

/-- In particular a matching instruction hidden anywhere in a proposed
group must appear at its own position. Positions past halt are absent. -/
theorem finish_mem (p : Recorder I keep) (j z : ℕ) :
    (j,z) ∈ p.finish.2.2 ↔ (walkPaired I capture []).1.2.reverse[j]? = some z ∧
      keep z = true := by
  rw [p.finish_spec.2.2.2.2.2]
  have eq := mem_marked keep 0 j z (walkPaired I capture []).1.2.reverse
  rwa [Nat.zero_add] at eq

/-- A short budget only makes the final literal traversal longer.
In particular budget zero issues every instruction individually. -/
def run (I : Input) (keep : ℕ → Bool) (depth budget : ℕ) :=
  ((start I keep).seek depth budget).finish

theorem run_spec (I : Input) (keep : ℕ → Bool) (depth budget : ℕ) :
    let r := run I keep depth budget
    r.1.pc = none ∧ memory r.1.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      r.1.acc.steps = pairedTicks I ∧ r.2.1 = (allCodes I).drop budget ∧
      r.2.2 = Replay.Batch.marked keep 0 (walkPaired I capture []).1.2.reverse := by
  let p := (start I keep).seek depth budget
  obtain ⟨halt,last,time,_,words,events⟩ := p.finish_spec
  have cut : p.state.acc.steps = min budget (pairedTicks I) := by
    unfold p
    rw [seek_time,show (start I keep).state.acc.steps = 0 from rfl,
      Nat.zero_add]
  refine ⟨halt,last,time,?_,events⟩
  change p.finish.2.1 = _
  rw [words,cut]
  rcases le_total budget (pairedTicks I) with fits | pastHalt
  · rw [min_eq_left fits]
  · rw [min_eq_right pastHalt,List.drop_eq_nil_of_le (capture_all I).2.le,
      List.drop_eq_nil_of_le ((capture_all I).2.le.trans pastHalt)]

/-- At the driver's final cut, irrespective of the selected words, the
literal continuation contains exactly 94 instructions on the empty input. -/
theorem empty_run (keep : ℕ → Bool) (depth : ℕ) :
    let I := Points.antichain 0
    let r := run I keep depth (pairedMinimum-94)
    r.1.pc = none ∧ r.1.acc.steps = 54806021878359603266699481585837885 ∧
      r.2.1.length = 94 ∧ r.2.2 = Replay.Batch.marked keep 0 (walkPaired I capture []).1.2.reverse := by
  let I := Points.antichain 0
  have clock : pairedTicks I = pairedMinimum := (paired_minimum I).2.mpr rfl
  obtain ⟨halt,_,time,tail,events⟩ := run_spec I keep depth (pairedMinimum-94)
  refine ⟨halt,time.trans clock,?_,events⟩
  change (run I keep depth (pairedMinimum-94)).2.1.length = 94
  rewrite [tail,List.length_drop,(capture_all I).2,clock]; decide

end HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
