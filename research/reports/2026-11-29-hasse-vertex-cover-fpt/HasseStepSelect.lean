import HassePairedLog

/-! A streaming observer which retains just one transition,
including the transition to halt when its rank is selected. -/
namespace HasseCounting.Stack.Replay

variable {K L : Type}

def selectEdge : Watch K L (ℕ × Option (Edge K L)) :=
  fun a c d => match a.1 with
    | 0 => a
    | 1 => (0, some (c,d))
    | n+2 => (n+1, a.2)

private theorem locked (xs : List (Edge K L)) (hit : Edge K L) :
    xs.foldl (fun b e => selectEdge b e.1 e.2) (0, some hit) = (0, some hit) := by
  induction xs with
  | nil => rfl
  | cons e es ih => exact ih

theorem select_fold (xs : List (Edge K L)) (j : ℕ) :
    (xs.foldl (fun b e => selectEdge b e.1 e.2) (j+1, none)).2 = xs[j]? := by
  induction xs generalizing j with
  | nil => simp
  | cons e es ih =>
    cases j with
    | zero =>
      change (es.foldl (fun b x => selectEdge b x.1 x.2) (0, some e)).2 = some e
      rw [locked]
    | succ j =>
      rw [List.getElem?_cons_succ]
      exact ih j

end HasseCounting.Stack.Replay

namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- Still walk to halt even if j = 0. Out-of-bounds requests return
no pair. The saved configurations include every stack on both sides. -/
def watchOne (I : Input) (j : ℕ) :=
  walkPaired I Replay.selectEdge (j+1, none)

theorem watch_one (I : Input) (j : ℕ) :
    let r := watchOne I j
    r.1.1 = pairedTicks I ∧ r.1.2.2 = (pairedLog I)[j]? ∧ r.2.1 = none ∧
      Replay.store r.2.2 = slots [] [] [] (encodeCount (count I)) := by
  obtain ⟨time, halt, final⟩ := walk_paired I Replay.selectEdge (j+1, none)
  have fold := Replay.select_fold (pairedLog I) j
  rw [paired_log_fold I Replay.selectEdge (j+1, none)] at fold
  exact ⟨time, fold, halt, final⟩

end HasseCounting.Stack.SampleSweep.Segment
