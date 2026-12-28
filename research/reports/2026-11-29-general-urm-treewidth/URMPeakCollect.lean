import URMPeakHeader

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head)
open Sequential.Serial.Ribbon hiding inspect
open Sequential.Serial.Ribbon.Spindle (cells footprint)
open Sequential.Serial.Memory.Frame (marks)

/-- The reversed stack fits exactly into the prefix vacated on the
source. No new cell can be needed even between a pop and a push. -/
def turnCut (r x : Head) (i : ℕ) :=
  Spindle.ForkStep.size (Spindle.ForkStep.after .copy i (Spindle.ForkStep.Turn.entry r x))

theorem turnCut_le (r x : Head) (i : ℕ) (f : List Bool)
    (free : x.free = r.live ++ f) : turnCut r x i ≤ cells r+cells x := by
  refine (Spindle.ForkStep.Turn.turn_room r x i).2.2.2.trans ?_
  simp only [cells,free,List.length_append]
  omega

/-- The four other tapes stay allocated all the way through the turn,
including both the expired timer and the empty temporary stack. -/
def restoreCut (s : Spindle.State) (i : ℕ) :=
  turnCut s.saved s.source i + cells s.timer + cells s.renewed + cells s.held + cells s.ordered

theorem restoreCut_le (s : Spindle.State) (i : ℕ) (f : List Bool)
    (h : aligned f s) : restoreCut s i ≤ footprint s := by
  have cut := turnCut_le s.saved s.source i f h
  unfold restoreCut footprint
  omega

def collectCut (t x y : Head) (rewind : Bool) (i : ℕ) :=
  if rewind then restoreCut (getField t x y).1 i
  else footprint (Spindle.Needle.after i (Spindle.Needle.start (startField t x y))).data

theorem collectCut_le (t x y : Head) (rewind : Bool) (i : ℕ)
    (f : List Bool) (h : x.free = y.live ++ f) :
    collectCut t x y rewind i ≤ cells t+cells x+cells y+4*t.live.length := by
  let s := startField t x y
  have bound : collectCut t x y rewind i ≤ footprint s+4*s.timer.live.length := by
    cases rewind with
    | false => exact (Spindle.Needle.field s ⟨rfl,rfl,rfl,rfl⟩ i).2
    | true =>
      refine (restoreCut_le _ i f (aligned_field t x y f h)).trans ?_
      rw [getField_eq,← Spindle.trace_end (Spindle.run_trace (startField t x y))]
      exact Spindle.reuse_space s ⟨rfl,rfl,rfl,rfl⟩ _
  simpa only [s,startField,footprint,show cells blank = 0 from rfl,add_zero] using bound

theorem saved_le (w : ℕ) (pre xs f : List Bool) (rewind : Bool) (i : ℕ) :
    collectCut (timer w) ⟨xs,pre.reverse ++ f⟩ ⟨pre.reverse,[]⟩ rewind i ≤
      cells ⟨pre ++ xs,f⟩ + pre.length + 5*w := by
  refine (collectCut_le (timer w) ⟨xs,pre.reverse ++ f⟩ ⟨pre.reverse,[]⟩ rewind i f rfl).trans ?_
  simp only [timer,marks,cells,List.length_append,List.length_reverse,List.length_nil,
    List.length_replicate]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.turnCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.restoreCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.collectCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.saved_le
