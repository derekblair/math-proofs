import HasseSampleWindows
import HasseUnitEntry

/-! An alternative to supplying successful guide checks. A mounted
entry at each touched sample gives all the required words, even when
the packet reader would have to regroup the computation. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {xs : Issued.Ranges} {stop prior m n : ℕ}

theorem from_entries (le : m ≤ n) (last : n ≤ 147)
    (ready : m < n → ∀ k, m/3 ≤ k → 3*k < n → Prepared I k)
    (old : Issued.count stop xs = some prior)
    (test : fresh stop xs m n = true) :
    ∀ k, m ≤ k → k ≤ n → Transition I stop prior xs m k := by
  have props := (segment_spec le last).2.2.1
  have words (p : ℕ) (hp : p ∈ segment m n) :
      Tandem.checkInterval I 0 0 (fun _ => 793) (Probes.lo p,Probes.hi p) = true := by
    refine Prepared.probe ?_ (props p hp).2.1 0 0
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have lt := List.mem_range.mp hj
    apply ready (by omega)
    · unfold number
      omega
    · unfold number
      omega
  have fits : cutoff (segment m n) ≤ pairedTicks I := by
    apply (cutoff_le _ _).mpr
    intro p hp
    have pos := (Probes.address p (props p hp).2.1).2.2.2.2.1
    have code := (Tandem.check_interval I 0 0 _ _ _).mp (words p hp)
      (Probes.hi p-1) (by omega) (by omega)
    have lt := (List.getElem?_eq_some_iff.mp code).1
    rw [(capture_all I).2] at lt
    omega
  have order : Issued.Spaced 0 (cutoff (segment m n)) (ranges (segment m n)) :=
    spacing (chronological m n) (fun p h => (props p h).2.1) (fun _ _ => Nat.zero_le _)
      ((cutoff_le _ _).mp le_rfl)
  obtain ⟨u,rows,_,_,_,eq⟩ := GapPackets.collect_spec I id 0 0 _ _ fits order
  have pass : ∃ kept, GapPackets.removeOrdered 793 rows (ranges (segment m n)) = some kept := by
    apply (GapPackets.removeOrdered_iff eq fits order 793 0 0).mpr
    refine ⟨List.Sublist.refl _,?_⟩
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact words p hp
  obtain ⟨kept,accepted⟩ := pass
  exact of_selection last old ((fresh_iff old).mp test) fits order eq accepted

theorem prepared_third (ready : Prepared I 2) (old : Issued.count stop xs = some prior)
    (test : fresh stop xs 6 9 = true) :
    ∀ k, 6 ≤ k → k ≤ 9 → Transition I stop prior xs 6 k := by
  refine from_entries (by decide) (by decide) ?_ old test
  intro _ j low high
  rwa [show j = 2 by omega]

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
