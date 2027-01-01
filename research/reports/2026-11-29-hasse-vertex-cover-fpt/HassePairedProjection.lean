import HasseProjectionReplay
import HasseStepSelect
import HassePairedMinimum

/-! Complete projected observations from the encoded input alone.
Neither the number of steps nor the number of calls is supplied. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Replay.Projection
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def pairedBlocks (I : Input) : Blocks Event :=
  match discover pairedSite I 0 (outsideTicks I) with
  | none => []
  | some w => projectSchedule I w

/-- Equality of event lists, including multiplicities and order.
Only three blocks per call are needed in addition to the caller steps. -/
theorem paired_blocks (I : Input) :
    decode (pairedBlocks I) = (pairedLog I).map observeEdge ∧
      (pairedBlocks I).length = outsideTicks I + 3 * (Loop.indices I).length := by
  obtain ⟨w, idx, _, ok, _, found⟩ := paired_schedule I
  have time := (check_trace pairedSite I _ 0 w.last w.cuts (interpolation_clock I) ok).halt_length
    (paired_exact I)
  have mapped := congrArg (List.map (interpolationTicks I)) idx
  simp only [List.map_map, Function.comp_def] at mapped
  rw [Nat.mul_zero, Nat.add_zero, pairedTicks, ← mapped] at time
  have price : outside w.last w.cuts = outsideTicks I := Nat.add_right_cancel time
  have size := congrArg List.length idx
  rw [List.length_map] at size
  rw [pairedBlocks, found (outsideTicks I), ite_eq_left (le_refl (outsideTicks I))]
  have result := project_schedule I w ok
  rw [price, size] at result
  exact result

theorem paired_block_ticks (I : Input) : ticks (pairedBlocks I) = pairedTicks I := by
  rw [← decode_length, (paired_blocks I).1, List.length_map, (paired_log I).2]

/-- This lookup visits blocks only. The reference selector issues
the original instructions one by one and continues through halt. -/
theorem paired_block_lookup (I : Input) (j : ℕ) :
    lookup (pairedBlocks I) j = (watchOne I j).1.2.2.map observeEdge ∧
      (lookup (pairedBlocks I) j = none ↔ pairedTicks I ≤ j) := by
  rw [lookup_eq]
  refine ⟨?_, ?_⟩
  · rw [(paired_blocks I).1, List.getElem?_map, (watch_one I j).2.1]
  · rw [List.getElem?_eq_none_iff, decode_length, paired_block_ticks]

theorem paired_block_fold {A : Type} (I : Input) (f : A → Event → A) (a : A) :
    (decode (pairedBlocks I)).foldl f a =
      (walkPaired I (fun b c d => f b (observeEdge (c,d))) a).1.2 := by
  rw [(paired_blocks I).1, List.foldl_map]
  exact paired_log_fold I (fun b c d => f b (observeEdge (c,d))) a

theorem antichain_blocks (I : Input) (h : (Exec.core I).length = 0) :
    (pairedBlocks I).length = zeroOutside I.n + 3 ∧
      ticks (pairedBlocks I) = antichainPaired I.n := by
  rw [(paired_blocks I).2, zero_outside I h, zero_indices I h, paired_block_ticks,
    (zero_clocks I h).1]
  exact ⟨rfl, rfl⟩

/-- Scalar reductions only. No enumeration of the long private runs. -/
theorem paired_blocks_zero :
    let I := Points.antichain 0
    (pairedBlocks I).length = 160 ∧ ticks (pairedBlocks I) = 54806021878359603266699481585837885 ∧
      decode (pairedBlocks I) = (pairedLog I).map observeEdge := by
  let I := Points.antichain 0
  have h := (emptyCore_iff I).mpr (Points.antichain_cover 0)
  have len : (pairedBlocks I).length = 160 := by
    rw [(antichain_blocks I h).1]
    show zeroOutside (Points.antichain 0).n + 3 = 160
    rfl
  have time := (paired_block_ticks I).trans ((paired_minimum I).2.mpr rfl)
  exact ⟨len, time, (paired_blocks I).1⟩

end HasseCounting.Stack.SampleSweep.Segment
