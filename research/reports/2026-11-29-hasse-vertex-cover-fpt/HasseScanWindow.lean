import HasseRecorderIndex

/-! Issue the current instruction and a window around the expected
empty read. The height is measured on the live tape before issue.
The theorem identifies the exact literal positions. Whether the
central word is a failed read is checked separately by the driver. -/
namespace HasseCounting.Stack.Replay.Batch

def tapeHeight (v : Tape) := (v.map fun b => b.2.size 0).sum

theorem tapeHeight_eq (v : Tape) : tapeHeight v = (bitsAt 0 v).length := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨b,n⟩ := p
    simp only [tapeHeight,List.map_cons,List.sum_cons,bitsAt,List.length_append,
      List.length_replicate] at ih ⊢
    rw [ih]

end HasseCounting.Stack.Replay.Batch

namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {I : Input} {keep : ℕ → Bool}

def scanWindow (p : Recorder I keep) (depth h : ℕ) :=
  let one := p.observe 1
  let edge := (one.1.seek depth (h-9)).observe 17
  (edge.1,one.2,edge.2)

theorem scanWindow_spec (p : Recorder I keep) (depth h : ℕ)
    (room : 9 ≤ h) (fits : p.state.acc.steps + h + 9 ≤ pairedTicks I) :
    let r := p.scanWindow depth h
    let xs := (walkPaired I capture []).1.2.reverse
    r.1.state.acc.steps = p.state.acc.steps + h + 9 ∧
      r.2.1 = (xs.drop p.state.acc.steps).take 1 ∧
      r.2.2 = (xs.drop (p.state.acc.steps + h - 8)).take 17 ∧
      r.2.2[8]? = xs[p.state.acc.steps + h]? := by
  let a := p.observe 1
  let b := a.1.seek depth (h-9)
  have first : a.1.state.acc.steps = p.state.acc.steps+1 :=
    (p.observe_spec 1).1.trans (min_eq_left (by omega))
  have atEdge : b.state.acc.steps = p.state.acc.steps+h-8 := by
    unfold b
    rw [seek_time,first]
    omega
  obtain ⟨time,words⟩ := b.observe_spec 17
  rw [atEdge] at time words
  rw [min_eq_left (by omega),show p.state.acc.steps+h-8+17 = p.state.acc.steps+h+9
    by omega] at time
  rw [(capture_all I).1]
  refine ⟨time,(p.observe_spec 1).2,words,?_⟩
  change (b.observe 17).2[8]? = _
  rw [words,List.getElem?_take_of_lt (by decide : 8 < 17),List.getElem?_drop,
    show p.state.acc.steps+h-8+8 = p.state.acc.steps+h by omega]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
