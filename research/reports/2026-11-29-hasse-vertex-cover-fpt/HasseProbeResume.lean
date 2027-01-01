import HasseLaterProbes

/-! Half-open ranges of the later-probe schedule. A restart uses
the index in the native job list, not the absolute probe number. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def segment (m n : ℕ) := (List.range (n-m)).map fun i => number (m+i)

theorem split_at {m n : ℕ} (le : m ≤ n) :
    later n = later m ++ segment m n := by
  unfold later segment
  conv => lhs; rw [← Nat.add_sub_of_le le,List.range_add,List.map_append,List.map_map]
  rfl

theorem segment_spec {m n : ℕ} (le : m ≤ n) (bound : n ≤ 147) :
    (segment m n).length = n-m ∧ (segment m n).Nodup ∧
    (∀ p ∈ segment m n, p ∉ later m ∧ p < 196 ∧ Probes.parts p = 56) ∧
    schedule (later n) = schedule (later m) ++ schedule (segment m n) ∧
    Issued.volume (ranges (later n)) =
      Issued.volume (ranges (later m)) + Issued.volume (ranges (segment m n)) := by
  obtain ⟨_,nd,ok⟩ := prefix_spec n bound
  rw [split_at le] at nd ok ⊢
  have h := List.nodup_append.mp nd
  refine ⟨by rw [segment,List.length_map,List.length_range],h.2.1,?_,?_,?_⟩
  · intro p hp
    exact ⟨fun old => h.2.2 p old p hp rfl,ok p (List.mem_append_right _ hp)⟩
  · rewrite [schedule,List.flatMap_append]; rfl
  · simp only [Issued.volume,ranges,List.map_append,List.sum_append]

/-- The first restart is inside sample 1. These are schedule sizes
only, independent of success of any individual or grouped test. -/
theorem restart :
    segment 4 6 = [6,7] ∧ segment 6 9 = [9,10,11] ∧
    Issued.volume (ranges (segment 4 6)) = 3727551103157659 ∧
    Issued.volume (ranges (segment 4 147)) = 225459276351745486 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
