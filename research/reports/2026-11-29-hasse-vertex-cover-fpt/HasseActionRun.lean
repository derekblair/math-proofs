import HasseActionResume
import HasseAffineRun

/-! Two inspection stops and a continuation of the very same run to halt.
Changing a search depth at a stop cannot change any frequency. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def Counting (I : Input) (s : MachineState Tally) :=
  Accounted pairedCode (allCodes I) (slots [] [] [] (encodeCount (count I))) s

theorem count_start (I : Input) :
    Counting I ⟨some .header,boot I,Tally.start⟩ := by
  have links := (paired_log I).1
  rw [← boot_eq I] at links
  refine ⟨[],pairedLog I,links,rfl,rfl,rfl,?_⟩
  intro z
  simp [Tally.start,Tally.hits]

def inspectFirst (I : Input) (stop : Stop) :=
  executeTiles I 256 2500000 stop Tally.visit Tally.start

def inspectNext (I : Input) (first second : Stop) :=
  walk pairedCode pairedMatch 1024 Tally.visit second 12000000 (inspectFirst I first)

theorem count_first (I : Input) (first : Stop) : Counting I (inspectFirst I first) :=
  Accounted.pause (count_start I) pairedMatch 256 2500000 first

theorem count_next (I : Input) (first second : Stop) : Counting I (inspectNext I first second) :=
  Accounted.pause (count_first I first) pairedMatch 1024 12000000 second

def continueCount (I : Input) (first second : Stop) (depth : ℕ) :=
  finishTally pairedCode pairedMatch depth (inspectNext I first second)
    (Accounted.finishes (count_next I first second))

/-- The right hand side invokes the single-step observer on the paired code.
In particular the listed frequencies include the transition to halt. -/
theorem continue_exact (I : Input) (first second : Stop) (depth : ℕ) :
    let u := continueCount I first second depth
    u.pc = none ∧ memory u.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
    u.acc.steps = pairedTicks I ∧
    ∀ z, u.acc.hits z = ((walkPaired I capture []).1.2.reverse.filter (· == z)).length := by
  obtain ⟨halt,h⟩ := Accounted.finish (count_next I first second) pairedMatch depth
  obtain ⟨stackFile,time,counts⟩ := h.done halt
  rw [(capture_all I).1]
  exact ⟨halt,stackFile,time.trans (capture_all I).2,counts⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
