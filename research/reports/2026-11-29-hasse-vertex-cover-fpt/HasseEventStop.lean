import HassePairedEvents

/-! A live label may trigger an inspection before its time is known.
The event invariant survives an early stop or fuel exhaustion. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K]

def poll (P : Program K L) (eq : MatchPC L) (depth : ℕ) (keep : ℕ → Bool)
    (stop : L → File K → Bool) :
    ℕ → State K L Tally → Events → State K L Tally × Events
  | 0, s, rev => (s,rev)
  | _+1, ⟨none,v,a⟩, rev => (⟨none,v,a⟩,rev)
  | n+1, ⟨some l,v,a⟩, rev =>
    if stop l v then (⟨some l,v,a⟩,rev) else
    let r := advance P eq depth l v
    if r.2.2.quiet keep then
      poll P eq depth keep stop n (deposit a r) rev
    else
      let x := expose P l v
      poll P eq depth keep stop n (x.commit a) (remember keep a.steps x rev)

theorem Tracks.poll {P : Program K L} {es : List (Edge K L)} {t : Store K}
    {keep : ℕ → Bool} {s : State K L Tally} {rev : Events}
    (h : Tracks P es t keep s rev) (eq : MatchPC L) (depth fuel : ℕ)
    (stop : L → File K → Bool) :
    let u := Batch.poll P eq depth keep stop fuel s rev
    Tracks P es t keep u.1 u.2 := by
  induction fuel generalizing s rev with
  | zero => exact h
  | succ n ih =>
    obtain ⟨pc,v,a⟩ := s
    cases pc with
    | none => exact h
    | some l =>
      let r := advance P eq depth l v
      rw [Batch.poll]
      split
      · exact h
      · by_cases ok : r.2.2.quiet keep = true
        · rw [ite_eq_left ok]
          exact ih (h.skip (r := r) (advance_ok P eq depth l v).1 ok)
        · rw [ite_eq_right ok]
          exact ih h.one

end HasseCounting.Stack.Replay.Batch

namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def pause {I : Input} {keep : ℕ → Bool} (p : Recorder I keep)
    (depth fuel : ℕ) (stop : Stop) : Recorder I keep :=
  let r := poll pairedCode pairedMatch depth keep stop fuel p.state p.rev
  ⟨r.1,r.2,p.valid.poll pairedMatch depth fuel stop⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
