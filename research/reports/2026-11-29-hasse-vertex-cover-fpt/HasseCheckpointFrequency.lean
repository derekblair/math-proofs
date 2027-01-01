import HassePairedCuts

/-! The difference between two accumulated word counts measures the
half-open interval between their clocks. The checkpoints need only be
aligned to the same input. Their searches can use different depths. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Checkpoint
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input}

theorem hits_prefix (p : Checkpoint I) (z : ℕ) :
    p.state.acc.hits z = (((allCodes I).take p.state.acc.steps).filter (· == z)).length := by
  obtain ⟨pre,tail,_,split,time,_,counts⟩ := (show Counting I p.state from p.valid.counts)
  rw [split,time,List.take_left,counts]

def frequency (p q : Checkpoint I) (z : ℕ) :=
  q.state.acc.hits z - p.state.acc.hits z

theorem frequency_eq (p q : Checkpoint I) (z : ℕ) {a b : ℕ}
    (left : p.state.acc.steps = a) (right : q.state.acc.steps = b) (le : a ≤ b) :
    p.frequency q z = ((((allCodes I).drop a).take (b-a)).filter (· == z)).length := by
  have cut : (allCodes I).take b = (allCodes I).take a ++ ((allCodes I).drop a).take (b-a) :=
    (congrArg (fun k => (allCodes I).take k) (Nat.add_sub_of_le le).symm).trans List.take_add
  rw [frequency,q.hits_prefix,p.hits_prefix,right,left,cut,List.filter_append,
    List.length_append,Nat.add_sub_cancel_left]

/-- Compare with an individual observation even if a seek crosses
many packet boundaries. The observation occurs only in the proof. -/
theorem frequency_observe (p : Checkpoint I) (depth n z : ℕ)
    (fits : p.state.acc.steps+n ≤ pairedTicks I) :
    p.frequency (p.seek depth n) z = ((p.observe n).2.filter (· == z)).length := by
  have right := (p.seek_time depth n).trans (min_eq_left fits)
  rw [frequency_eq p _ z rfl right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    (p.observe_spec n).2]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Checkpoint
