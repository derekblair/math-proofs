import HasseAffineDrive
import HasseAffineComplete

/-! An input-only run with the original PC as its sole stop test.
The depth limits search for a repeating row, never the length of
the execution. The observer sees the ordered stack actions. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem boot_finishes (I : Input) :
    Replay.Batch.Finishes pairedCode (some .header) (boot I) := by
  have full := (paired_log I).1
  rw [← boot_eq I] at full
  exact ⟨_,_,full⟩

def runToHalt {A : Type} (I : Input) (depth : ℕ) (observe : A → Tile → A) (a : A) :=
  drive pairedCode pairedMatch depth observe a (some .header) (boot I) (boot_finishes I)

theorem run_eq {A : Type} (I : Input) (depth : ℕ) (observe : A → Tile → A) (a : A) :
    runToHalt I depth observe a =
      executeTiles I depth (pairedTicks I) (fun _ _ => false) observe a :=
  drive_eq (P := pairedCode) (eq := pairedMatch) (depth := depth) observe (pairedTicks I)
    ⟨some .header,boot I,a⟩ (boot_finishes I) (sufficient I depth (pairedTicks I) observe a le_rfl)

theorem run_time (I : Input) (depth : ℕ) :
    let r := runToHalt I depth charge 0
    r.pc = none ∧ r.acc = pairedTicks I ∧
      memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) := by
  rw [run_eq]
  exact complete_pass I depth (pairedTicks I) le_rfl

/-- Keep the action words, with no supplied costs or visit records.
After expansion the comparison is pointwise in chronological order. -/
def recordAll (I : Input) (depth : ℕ) :=
  runToHalt I depth (fun xs x => x :: xs) ([] : List Tile)

theorem run_actions (I : Input) (depth : ℕ) :
    let r := recordAll I depth
    r.pc = none ∧ r.acc.reverse.flatMap Tile.expand = (walkPaired I capture []).1.2.reverse := by
  dsimp only [recordAll]
  rw [run_eq,(capture_all I).1]
  have halt := sufficient I depth (pairedTicks I) (fun xs x => x :: xs) ([] : List Tile) le_rfl
  exact ⟨halt,transcript_exact I depth (pairedTicks I) halt⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
