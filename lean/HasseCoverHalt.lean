import HasseSoloRun

/-! Standalone grouped execution. No positions, sample values, trial
counts, output image or duration are arguments to the machine.
The other driver tests windows and independently reads the packets. -/
namespace HasseCoverHalt
open HasseCounting.Stack
open HasseCounting.Stack.SampleSweep Replay.Batch
open HasseCounting.Stack.SampleSweep.Segment.Witness
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

#print axioms HasseCounting.Stack.SampleSweep.Segment.Witness.solo_pair
#print axioms HasseCounting.Stack.SampleSweep.Segment.Witness.solo_halt
#print axioms HasseCounting.Stack.SampleSweep.Segment.Witness.empty_solo

def check : IO Unit := do
  let s := solo (Points.antichain 0) 65536
  let out : Bus → Tape := fun k => if k = .output then [(true,Span.one)] else []
  unless s.pc.isNone && decide (∀ k, read k s.stacks = out k) do
    throw <| IO.userError "wrong paired halt configuration"
  let h := s.acc
  let rows := h.bins.toList.mergeSort (fun a b => decide (a.1 ≤ b.1))
  unless rows.all (fun p => decide (0 < p.2)) && (rows.map Prod.snd).sum == h.steps &&
      h.steps == Segment.pairedMinimum && h.hits 29 == 50 do
    throw <| IO.userError "wrong paired halt tally"
  let some a := h.runs.first | throw <| IO.userError "missing first word"
  let some b := h.runs.last | throw <| IO.userError "missing last word"
  let words := String.intercalate " " (rows.map fun p => s!"{p.1}*{p.2}")
  IO.println s!"SoloHalt n 0 count 1 steps {h.steps}."
  IO.println s!"SoloActions n 0 terms 49 steps {h.steps} words {words}."
  IO.println s!"SoloRuns n 0 terms 49 steps {h.steps} runs {h.runs.count} first {a} last {b}."

#eval check

end HasseCoverHalt
