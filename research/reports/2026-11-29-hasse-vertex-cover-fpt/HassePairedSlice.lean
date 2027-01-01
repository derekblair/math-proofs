import HassePairedPath

/-! Read any interval independently, in absolute order. Concatenating
the three intervals recovers the actual observer log, including when
the selected interval is empty or spans the entire run. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def pairedSlice (I : Input) (start len : ℕ) : List PairedEdge :=
  (List.range len).map fun k => (frameAt I (start+k), frameAt I (start+k+1))

theorem slice_linked (I : Input) (start len : ℕ) (le : start+len ≤ pairedTicks I) :
    Replay.Linked pairedCode (frameAt I start) (pairedSlice I start len)
      (frameAt I (start+len)) := by
  induction len with
  | zero => rfl
  | succ k ih =>
    have last := frame_step I (j := start+k) (by omega)
    rw [pairedSlice, List.range_succ, List.map_append, List.map_singleton]
    exact (ih (by omega)).append ⟨rfl, last, rfl⟩

theorem paired_log_slice (I : Input) (start len : ℕ) (le : start+len ≤ pairedTicks I) :
    pairedLog I = (pairedSlice I 0 start ++ pairedSlice I start len) ++
      pairedSlice I (start+len) (pairedTicks I - (start+len)) := by
  have front := slice_linked I 0 start (by omega)
  rw [Nat.zero_add] at front
  have tail := slice_linked I (start+len) (pairedTicks I - (start+len)) (by omega)
  rw [Nat.add_sub_of_le le] at tail
  have all := (front.append (slice_linked I start len le)).append tail
  rw [(full_path I).1, (full_path I).2.2.1] at all
  exact ((paired_log I).1.unique all rfl rfl).1

/-- Reconstruct the result of any streaming observation by folding
the pairs in order, independently of the representation of the stacks. -/
theorem paired_slice_fold {A : Type} (I : Input) (f : PairedWatch A) (a : A) :
    (pairedSlice I 0 (pairedTicks I)).foldl (fun b e => f b e.1 e.2) a =
      (walkPaired I f a).1.2 := by
  have eq := paired_log_slice I (pairedTicks I) 0 (by omega)
  have empty (j : ℕ) : pairedSlice I j 0 = [] := rfl
  simp only [Nat.add_zero, Nat.sub_self, empty, List.append_nil] at eq
  rw [← eq]
  exact paired_log_fold I f a

end HasseCounting.Stack.SampleSweep.Segment
