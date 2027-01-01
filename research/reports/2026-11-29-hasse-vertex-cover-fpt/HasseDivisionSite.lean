import HasseUnitEntry
import HasseTableFlow

/-! The ordinary division flow already determines both label maps.
The input condition can therefore be stated at the caller's seven
named stacks, without a separate routine wiring hypothesis. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open HasseVertexCoverFPT (Input)
open Replay.Batch Routines
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private theorem relabel {K J L M : Type} (c : Code K L) (wire : K → J) (addr : L → M) :
    (c.mount wire id).mount (fun k => k) addr = c.mount wire addr := by
  induction c with
  | jump => rfl
  | halt => rfl
  | put k b q ih => exact congrArg (Code.put (wire k) b) ih
  | take k f ih => exact congrArg (Code.take (wire k)) (funext ih)

theorem div_placed {K L : Type} [DecidableEq K] {P : Program K L}
    {u : Arith.Wiring K} (distinct : u.list.Nodup)
    {addr : (Arith.divFlow u).Lbl → L} {next : L}
    (site : Placed P (Arith.divFlow u) addr next) :
    Mounted P (u.rename distinct) divPass (fun x => addr (.inl x)) (fun _ => next) := by
  intro x
  exact (site (.inl x)).trans
    (relabel (divPass x) u.map (Sum.elim (fun y => addr (.inl y)) (fun _ => next)))

theorem prepared_of_flow {I : Input} {k : ℕ} {s : Active} {u : Arith.Wiring Bus}
    {addr : (Arith.divFlow u).Lbl → Label pairedBody.Lbl} {next : Label pairedBody.Lbl}
    {sx sy : Bool} (site : Placed pairedCode (Arith.divFlow u) addr next)
    (distinct : u.list.Nodup) (aligned : Aligned I s) (time : s.acc.steps = entry k)
    (pc : s.pc = some (addr (.inl (.run sx sy .start))))
    (registers : ∀ r, memory s.stacks 0 (u.map r) = operands r) :
    Prepared I k :=
  ⟨s,u.rename distinct,fun x => addr (.inl x),fun _ => next,sx,sy,
    aligned,time,div_placed distinct site,pc,registers⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
