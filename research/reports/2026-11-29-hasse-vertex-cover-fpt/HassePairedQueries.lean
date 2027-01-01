import HasseTileQueries
import HassePairedFocus

/-! Query any ordered set of instruction positions in one pass through
the original paired code. Neither the full transcript nor the history
of tiles is retained. The live program counter controls termination. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def answerAt (I : Input) (depth : ℕ) (gs : List ℕ) :=
  runToHalt I depth Queries.visit ⟨gs,[]⟩

theorem answerAt_spec (I : Input) (depth : ℕ) (gs : List ℕ) :
    let r := answerAt I depth gs
    r.pc = none ∧ memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      r.acc = (walkPaired I capture []).1.2.reverse.foldl Queries.one ⟨gs,[]⟩ := by
  let q : Queries := ⟨gs,[]⟩
  have halt := sufficient I depth (pairedTicks I) Queries.visit q le_rfl
  obtain ⟨last,ts,acc,words,_⟩ :=
    execute_halt I depth (pairedTicks I) (fun _ _ => false) Queries.visit q halt
  rw [Queries.fold_eq,words] at acc
  dsimp only [answerAt]
  rw [run_eq,(capture_all I).1]
  exact ⟨halt,last,acc.symm⟩

/-- The queried word also agrees with taking one literal step at the
chosen position, even if the two searches choose different groups. -/
theorem answerAt_step (I : Input) (depth other j : ℕ) :
    (answerAt I depth [j]).acc.rev.head? =
      ((inspectAt I other j).map Shot.edge).map (Replay.Actions.edgeStamp pairedCode) := by
  rw [(answerAt_spec I depth [j]).2.2,Queries.single_eq,(capture_all I).1,
    inspect_at,(watch_one I j).2.1,allCodes,codes,List.getElem?_map]

theorem answerAt_miss (I : Input) (depth j : ℕ) :
    (answerAt I depth [j]).acc.rev.head? = none ↔ pairedTicks I ≤ j := by
  rw [(answerAt_spec I depth [j]).2.2,Queries.single_eq,(capture_all I).1,
    List.getElem?_eq_none_iff,(capture_all I).2]

theorem answerAt_all (I : Input) (depth : ℕ) (gs : List ℕ) :
    (answerAt I depth (List.replicate (pairedTicks I) 0 ++ gs)).acc =
      ⟨gs,(walkPaired I capture []).1.2⟩ := by
  rw [(answerAt_spec I depth _).2.2]
  have len : (walkPaired I capture []).1.2.reverse.length = pairedTicks I := by
    rw [(capture_all I).1,(capture_all I).2]
  rw [← len,Queries.dense_eq,List.reverse_reverse,List.append_nil]

theorem empty_index (depth j : ℕ) :
    (answerAt (Points.antichain 0) depth [j]).acc.rev.head? = none ↔
      54806021878359603266699481585837885 ≤ j := by
  have eq : pairedTicks (Points.antichain 0) = pairedMinimum :=
    (paired_minimum (Points.antichain 0)).2.mpr rfl
  rewrite [answerAt_miss,eq]; rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness
