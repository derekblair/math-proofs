import HasseWidthCursor
import HassePairedCursor

/-! Start in any row of the unary builder. For later ranks, resume
at the last empty test, so even the first mask instruction is reached
without issuing a successful iteration of the long width loops. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def widthCursor (I : Input) (j : ℕ) : Cursor :=
  let i := min j (finishCost 66283 I.n - 1)
  let r := widthPoint I i
  Packed.advance pairedCode (j-i) (some r.1) r.2

theorem width_cursor (I : Input) (h : (Exec.core I).length = 0) (j : ℕ) :
    Located I (widthBoundary I.n+j) (widthCursor I j) := by
  let i := min j (finishCost 66283 I.n - 1)
  have le : i ≤ j := min_le_left _ _
  have bound : i < finishCost 66283 I.n := by
    have pos : 0 < finishCost 66283 I.n := by
      unfold finishCost
      exact Nat.add_pos_right _ (Nat.zero_lt_succ 66283)
    exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt pos Nat.zero_lt_one)
  have front := width_trace I h i bound
  obtain ⟨a, limit, tail, spent⟩ := Packed.advance_trace pairedCode (j-i)
    (some (widthPoint I i).1) (widthPoint I i).2
  refine ⟨a + (widthBoundary I.n+i), by omega, front.append tail, ?_⟩
  intro live
  rw [spent live]
  omega

end HasseCounting.Stack.SampleSweep.Segment
