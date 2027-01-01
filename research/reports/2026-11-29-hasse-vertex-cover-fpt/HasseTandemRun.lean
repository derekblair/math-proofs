import HasseTandemTile
import HasseAffineRun

/-! A grouped producer supplies one tile at a time to two live
cursors. The accepting computation checks every original instruction
against the current tile by position. No list of tiles is an input
to the execution from the header. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input}

private theorem rejected (depth : ℕ) (ts : List Tile) :
    ts.foldl (consume depth) (none : Option (Tandem I)) = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

theorem consume_stream (p : Tandem I) (depth : ℕ) (ts : List Tile) (tail : List ℕ) :
    (∃ q, ts.foldl (consume depth) (some p) = some q ∧ (allCodes I).drop q.time = tail) ↔
      (allCodes I).drop p.time = ts.flatMap Tile.expand ++ tail := by
  induction ts generalizing p with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons,List.flatMap_cons,List.append_assoc,← consume_iff p depth t]
    cases consume depth (some p) t with
    | none => rw [rejected]; simp
    | some q => simpa using ih q

private theorem exhausted (p : Tandem I) :
    (allCodes I).drop p.time = [] ↔ p.lead.state.pc = none := by
  rw [p.lead.valid.halt_iff,(paired_log I).2]
  have le : p.time ≤ pairedTicks I := p.lead.valid.le.trans_eq (paired_log I).2
  change _ ↔ p.time = pairedTicks I
  constructor
  · intro done
    have size := congrArg List.length done
    rw [List.length_drop,(capture_all I).2,List.length_nil] at size
    omega
  · intro last
    exact List.drop_eq_nil_of_le ((capture_all I).2.trans last.symm).le

/-- Arbitrary supplied tiles pass through halt exactly when their
expansion is the full unread suffix, regardless of the grouping. -/
theorem consume_exact (p : Tandem I) (depth : ℕ) (ts : List Tile) :
    (∃ q, ts.foldl (consume depth) (some p) = some q ∧ q.lead.state.pc = none) ↔
      (allCodes I).drop p.time = ts.flatMap Tile.expand := by
  simpa only [exhausted,List.append_nil] using p.consume_stream depth ts []

def crossCheck (I : Input) (depth other : ℕ) :=
  runToHalt I depth (consume other) (some (start I))

/-- Neither a guessed duration nor a proposed transcript is needed.
The producer and both consumers halt with the count. The proof uses
the reference log, which is absent from the three executions. -/
theorem cross_check (I : Input) (depth other : ℕ) :
    let r := crossCheck I depth other
    r.pc = none ∧ memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      ∃ q, r.acc = some q ∧ q.time = pairedTicks I ∧
        q.lead.state.pc = none ∧ q.follow.state.pc = none ∧
        memory q.lead.state.stacks 0 = memory r.stacks 0 ∧
        memory q.follow.state.stacks 0 = memory r.stacks 0 := by
  let a := some (start I)
  have halt := sufficient I depth (pairedTicks I) (consume other) a le_rfl
  obtain ⟨out,ts,fold,words,_⟩ :=
    execute_halt I depth (pairedTicks I) (fun _ _ => false) (consume other) a halt
  have full : (allCodes I).drop (start I).time = ts.flatMap Tile.expand := by
    rw [show (start I).time = 0 from rfl,List.drop_zero,words]
  obtain ⟨q,ok,last⟩ := ((start I).consume_exact other ts).mpr full
  have time := q.lead.valid.halt_iff.mp last
  have done := q.follow.valid.halt_iff.mpr (q.sync.symm.trans time)
  dsimp only [crossCheck]
  rw [run_eq]
  exact ⟨halt,out,q,fold.symm.trans ok,time.trans (paired_log I).2,last,done,
    (q.lead.valid.counts.done last).1.trans out.symm,
    (q.follow.valid.counts.done done).1.trans out.symm⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
