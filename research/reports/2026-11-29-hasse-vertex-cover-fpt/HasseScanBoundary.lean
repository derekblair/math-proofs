import HasseScanWindow
import HassePairedFront

/-! Issue the probe and a symmetric interval around the end of a scan.
Only the gap between them uses grouped execution. Each position of
the interval has a compiled instruction with the returned word. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {I : Input} {keep : ℕ → Bool}

def boundary (p : Recorder I keep) (depth h radius : ℕ) :=
  let first := p.observe 1
  let steps := (first.1.seek depth (h-radius-1)).observe (2*radius+1)
  (steps.1,first.2,steps.2)

theorem boundary_spec (p : Recorder I keep) (depth h radius : ℕ)
    (room : radius < h) (fits : p.state.acc.steps+h+radius+1 ≤ pairedTicks I) :
    let r := p.boundary depth h radius
    let base := p.state.acc.steps+h-radius
    r.1.state.acc.steps = p.state.acc.steps+h+radius+1 ∧
      r.2.1 = ((allCodes I).drop p.state.acc.steps).take 1 ∧
      r.2.2 = ((allCodes I).drop base).take (2*radius+1) ∧
      ∀ j < 2*radius+1, r.2.2[j]? = (allCodes I)[base+j]? := by
  let a := p.observe 1
  let b := a.1.seek depth (h-radius-1)
  have first : a.1.state.acc.steps = p.state.acc.steps+1 :=
    (p.observe_spec 1).1.trans (min_eq_left (by omega))
  have start : b.state.acc.steps = p.state.acc.steps+h-radius := by
    unfold b
    rw [seek_time,first]
    omega
  obtain ⟨time,words⟩ := b.observe_spec (2*radius+1)
  rw [start] at time words
  refine ⟨?_,(p.observe_spec 1).2,words,?_⟩
  · change (b.observe (2*radius+1)).1.state.acc.steps = _
    rw [time]
    omega
  · intro j lt
    change (b.observe (2*radius+1)).2[j]? = _
    rw [words,List.getElem?_take_of_lt lt,List.getElem?_drop]

theorem boundary_compiled (p : Recorder I keep) (depth h radius other j : ℕ)
    (room : radius < h) (fits : p.state.acc.steps+h+radius+1 ≤ pairedTicks I)
    (lt : j < 2*radius+1) :
    let i := p.state.acc.steps+h-radius+j
    ∃ x, inspectAt I other i = some x ∧ CompiledAt I i x ∧
      (p.boundary depth h radius).2.2[j]? = some x.code := by
  dsimp only
  rw [(p.boundary_spec depth h radius room fits).2.2.2 j lt]
  exact inspect_compiled I other _ (by omega)

end HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
