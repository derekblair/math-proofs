import HasseTileReplay
import HassePairedSupply

/-! Two machines starting at the same header. The first produces
tiles from its own live stacks. The second receives just the tiles,
decodes every word, checks its own stacks and issues one compiled
instruction. No call substitution, injected checkpoint or supplied
duration occurs in either machine. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def replayTiles (I : Input) (depth : ℕ) :=
  runToHalt I depth (ReaderState.visit pairedCode) (some (origin I))

theorem replay_tiles (I : Input) (depth : ℕ) :
    let r := replayTiles I depth
    r.pc = none ∧ ∃ u, r.acc = some u ∧ u.pc = none ∧
      memory u.stacks 0 = memory r.stacks 0 ∧
      memory u.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      u.acc.steps = pairedTicks I ∧
      u.acc.runs = (walkPaired I countRuns WordRuns.start).1.2 ∧
      ∀ z, u.acc.hits z = ((allCodes I).filter (· == z)).length := by
  let see := ReaderState.visit pairedCode
  let a := some (origin I)
  have halt := sufficient I depth (pairedTicks I) see a le_rfl
  obtain ⟨output,ts,acc,words,_⟩ :=
    execute_halt I depth (pairedTicks I) (fun _ _ => false) see a halt
  have fromInput := aligned_start I
  obtain ⟨u,ok,last⟩ := fromInput.supply_all
  obtain ⟨valid,_,_⟩ := fromInput.supply ok
  obtain ⟨out,steps,hits⟩ := valid.counts.done last
  rw [show (origin I).acc.steps = 0 from rfl,List.drop_zero] at ok
  have accepted : ts.foldl see a = some u := by
    unfold see
    rw [ReaderState.fold_eq,words]
    exact ok
  dsimp only [replayTiles]
  rw [run_eq]
  exact ⟨halt,u,acc.symm.trans accepted,last,out.trans output.symm,out,
    steps.trans (capture_all I).2,runs_halt valid last,hits⟩

theorem empty_tile_replay (depth : ℕ) :
    let I := Points.antichain 0
    let r := replayTiles I depth
    r.pc = none ∧ ∃ u, r.acc = some u ∧ u.pc = none ∧
      u.acc.steps = 54806021878359603266699481585837885 ∧
      memory u.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      u.acc.runs = (walkPaired I countRuns WordRuns.start).1.2 := by
  let I := Points.antichain 0
  have time : pairedTicks I = pairedMinimum := (paired_minimum I).2.mpr rfl
  obtain ⟨halt,u,ok,last,_,out,steps,runs,_⟩ := replay_tiles I depth
  exact ⟨halt,u,ok,last,steps.trans time,out,runs⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
