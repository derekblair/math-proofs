import HasseProbeCompletion

/-! Relate the native order to absolute probe numbers. The fourth
later probe starts the next sample. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def number (j : ℕ) := 4*(j/3) + j%3 + 1
def later (n : ℕ) := (List.range n).map number

theorem numbering (p : ℕ) : p ∈ later 147 ↔ p < 196 ∧ p%4 ≠ 0 := by
  rw [later,List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have := List.mem_range.mp hj
    unfold number
    omega
  · rintro ⟨bound,rem⟩
    refine ⟨3*(p/4)+p%4-1,List.mem_range.mpr (by omega),?_⟩
    unfold number
    omega

theorem prefix_spec (n : ℕ) (le : n ≤ 147) :
    (later n).length = n ∧ (later n).Nodup ∧
      ∀ p ∈ later n, p < 196 ∧ Probes.parts p = 56 := by
  have inj : Function.Injective number := by
    intro i j h
    unfold number at h
    omega
  refine ⟨by rw [later,List.length_map,List.length_range],
    (List.nodup_map_iff inj).mpr List.nodup_range,?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have mem : number j ∈ later 147 :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr ((List.mem_range.mp hj).trans_le le),rfl⟩
  obtain ⟨lt,rem⟩ := (numbering _).mp mem
  exact ⟨lt,by rw [Probes.parts,ite_eq_right rem]⟩

/-- Schedule arithmetic alone, without an assertion of execution. -/
theorem volumes :
    later 3 = [1,2,3] ∧
    Issued.volume (ranges (later 3)) = 4717696281874296 ∧
    Issued.volume (ranges (later 147)) = 231167117812337052 ∧
    30753464378966719 + Issued.volume (ranges (later 3)) = 35471160660841015 ∧
    30753464510429494 + Issued.volume (ranges (later 3)) = 35471160792303790 := by
  decide +kernel

/-- The next prefix crosses the first sample boundary. -/
theorem fourth :
    later 4 = [1,2,3,5] ∧
    Probes.hi 5 - Probes.lo 5 = 990145178717270 ∧
    Issued.volume (ranges (later 4)) = 5707841460591566 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
