import HasseSampleRestart

/-! Stop the ordered reader at the last requested cut. The clock is
zero for an empty batch. Neither the global stopping time nor a
reachable checkpoint beyond this batch is needed to collect it. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def cutoff (ps : List ℕ) := ps.foldr (fun p t => max (Probes.hi p) t) 0

theorem cutoff_le (ps : List ℕ) (t : ℕ) :
    cutoff ps ≤ t ↔ ∀ p ∈ ps, Probes.hi p ≤ t := by
  have bound (f : ℕ → ℕ) :
      ps.foldr (fun p u => max (f p) u) 0 ≤ t ↔ ∀ p ∈ ps, f p ≤ t := by
    induction ps with
    | nil => simp
    | cons p ps ih => rw [List.foldr_cons,max_le_iff,ih,List.forall_mem_cons]
  exact bound Probes.hi

/-- Require a strict run only at the samples intersecting [m,n).
The cuts here come entirely from the restart indices. -/
theorem batch_order {I : Input} {m n : ℕ} (le : m ≤ n) (last : n ≤ 147)
    (runs : m < n → ∀ k, m/3 ≤ k → 3*k < n → Dispatched I k) :
    cutoff (segment m n) ≤ pairedTicks I ∧
    Issued.Spaced 0 (cutoff (segment m n)) (ranges (segment m n)) := by
  have props := (segment_spec le last).2.2.1
  constructor
  · apply (cutoff_le _ _).mpr
    intro p hp
    apply reached (props p hp).2.1
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have lt := List.mem_range.mp hj
    apply runs (by omega)
    · unfold number
      omega
    · unfold number
      omega
  · exact spacing (chronological m n) (fun p h => (props p h).2.1) (fun _ _ => Nat.zero_le _)
      ((cutoff_le _ _).mp le_rfl)

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
