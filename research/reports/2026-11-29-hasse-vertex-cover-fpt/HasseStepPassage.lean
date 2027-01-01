import HassePairedEvents

/-! A lossless section of the live run. Record short spans literally
and specify each constant span by its exact length and one word. Only
the specification expands a constant span. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

inductive Strip
  | issued (words : List ℕ)
  | repeated (n z : ℕ)

def Strip.words : Strip → List ℕ
  | .issued xs => xs
  | .repeated n z => List.replicate n z

variable {I : Input} {keep : ℕ → Bool}

structure Passage (p : Recorder I keep) where
  next : Recorder I keep
  parts : List Strip
  order : (allCodes I).drop p.state.acc.steps =
    parts.flatMap Strip.words ++ (allCodes I).drop next.state.acc.steps

namespace Passage
variable {p : Recorder I keep}

def append (a : Passage p) (b : Passage a.next) : Passage p where
  next := b.next
  parts := a.parts ++ b.parts
  order := by rw [a.order,b.order,List.flatMap_append,List.append_assoc]

theorem duration (a : Passage p) :
    p.state.acc.steps + (a.parts.flatMap Strip.words).length = a.next.state.acc.steps := by
  have len := congrArg List.length a.order
  have lo := p.valid.path.le
  have hi := a.next.valid.path.le
  rw [(paired_log I).2] at lo hi
  rw [List.length_append,List.length_drop,List.length_drop,(capture_all I).2] at len
  omega

/-- All positions, including those strictly inside the constant spans. -/
theorem at_step (a : Passage p) (j : ℕ) (hit : p.state.acc.steps+j < a.next.state.acc.steps) :
    (a.parts.flatMap Strip.words)[j]? = (walkPaired I capture []).1.2.reverse[p.state.acc.steps+j]? := by
  have lt : j < (a.parts.flatMap Strip.words).length := by
    have := a.duration
    omega
  rw [(capture_all I).1,← List.getElem?_drop,a.order,List.getElem?_append_left lt]

def issue (p : Recorder I keep) (len : ℕ) : Passage p :=
  let r := p.observe len
  ⟨r.1,[.issued r.2],by
    have time : r.1.state.acc.steps = min (p.state.acc.steps+len) (pairedTicks I) :=
      (p.observe_spec len).1
    have tail : (allCodes I).drop r.1.state.acc.steps =
        (allCodes I).drop (p.state.acc.steps+len) := by
      rw [time]
      rcases le_total (p.state.acc.steps+len) (pairedTicks I) with fits | pastHalt
      · rw [min_eq_left fits]
      · rw [min_eq_right pastHalt,List.drop_eq_nil_of_le (capture_all I).2.le,
          List.drop_eq_nil_of_le ((capture_all I).2.le.trans pastHalt)]
    have words : r.2 = ((allCodes I).drop p.state.acc.steps).take len := (p.observe_spec len).2
    rw [List.flatMap_singleton,Strip.words,words,tail,← List.drop_drop,List.take_append_drop]⟩

end Passage
end HasseCounting.Stack.SampleSweep.Segment.Witness
