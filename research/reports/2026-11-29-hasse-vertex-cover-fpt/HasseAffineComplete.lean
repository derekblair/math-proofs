import HasseAffinePaired
import HassePairedMinimum

/-! Exhaustion of a sufficient tile budget always reaches the original
halt. This is a worst-case guarantee, with no speedup assumption. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem sufficient {A : Type} (I : Input) (depth fuel : ℕ) (observe : A → Tile → A)
    (a : A) (enough : pairedTicks I ≤ fuel) :
    (executeTiles I depth fuel (fun _ _ => false) observe a).pc = none := by
  by_contra live
  let s : MachineState A := ⟨some .header,boot I,a⟩
  obtain ⟨zs,pre,le⟩ := walk_live pairedCode pairedMatch depth observe fuel s live
  have full := (paired_log I).1
  rw [← boot_eq I] at full
  obtain ⟨tail,split,more⟩ := pre.cut full
  have total := congrArg List.length split
  rw [List.length_map, (paired_log I).2, List.length_append, List.length_map] at total
  have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
  rw [empty,Replay.Linked] at more
  exact live (congrArg (fun c => c.l) more)

theorem complete_pass (I : Input) (depth fuel : ℕ) (enough : pairedTicks I ≤ fuel) :
    let r := throughHalt I depth fuel
    r.pc = none ∧ r.acc = pairedTicks I ∧
      memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) := by
  have halt := sufficient I depth fuel charge 0 enough
  exact ⟨halt,execute_time I depth fuel (fun _ _ => false) halt,
    (execute_halt I depth fuel (fun _ _ => false) charge 0 halt).1⟩

/-- Only the empty comparison matrix, depth and fuel enter the
transducer. There is no hypothesis about an observed execution. -/
theorem empty_pass (depth : ℕ) :
    let I := Points.antichain 0
    let r := throughHalt I depth pairedMinimum
    r.pc = none ∧ r.acc = 54806021878359603266699481585837885 ∧
    memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
    (transcript I depth pairedMinimum).acc.reverse.flatMap Tile.expand = allCodes I := by
  let I := Points.antichain 0
  have price : pairedTicks I = pairedMinimum := (paired_minimum I).2.mpr rfl
  obtain ⟨halt,time,result⟩ := complete_pass I depth pairedMinimum price.le
  have full := sufficient I depth pairedMinimum (fun xs x => x :: xs) ([] : List Tile) price.le
  exact ⟨halt,time.trans price,result,transcript_exact I depth pairedMinimum full⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
