import HasseSampleWindows

/-! A restart does not require a new gap hypothesis for the outstanding
jobs. No job in the completed part can pass the same window test again. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {xs : Issued.Ranges} {stop prior m k n : ℕ}

theorem split_segment (lo : m ≤ k) (hi : k ≤ n) :
    segment m n = segment m k ++ segment k n := by
  have eq := split_at (lo.trans hi)
  rw [split_at hi,split_at lo,List.append_assoc] at eq
  exact (List.append_cancel_left eq).symm

theorem Transition.residual (h : Transition I stop prior xs m k)
    (lo : m ≤ k) (hi : k ≤ n) (last : n ≤ 147)
    (old : Issued.count stop xs = some prior) (test : fresh stop xs m n = true) :
    let next := xs ++ schedule (segment m k)
    fresh stop next k n = true ∧
      ∀ p ∈ segment m k, Issued.bracketed stop next (Probes.lo p) (Probes.hi p) = false := by
  intro next
  have now : Issued.count stop next = some (prior + (price k-price m)) := h.1
  have kept : Issued.gaps stop next =
      (Issued.gaps stop xs).filter (fun r => !Issued.selectedGap (ranges (segment m k)) r) :=
    h.2.2.1
  have holes := (fresh_iff old).mp test
  have nd := distinct (segment_spec (lo.trans hi) last).2.1
  rw [split_segment lo hi] at holes nd
  rw [ranges,List.map_append] at nd
  have disj := (List.nodup_append.mp nd).2.2
  constructor
  · apply (fresh_iff now).mpr
    intro p hp
    rw [kept,List.mem_filter]
    refine ⟨holes p (List.mem_append_right _ hp),?_⟩
    have laterGap : (Probes.lo p,Probes.hi p) ∈ ranges (segment k n) :=
      List.mem_map.mpr ⟨p,hp,rfl⟩
    have miss : (Probes.lo p,Probes.hi p) ∉ ranges (segment m k) :=
      fun mem => disj _ mem _ laterGap rfl
    simp [Issued.selectedGap,miss]
  · intro p hp
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,Issued.bracketed_iff now,kept,List.mem_filter]
    have mem : (Probes.lo p,Probes.hi p) ∈ ranges (segment m k) :=
      List.mem_map.mpr ⟨p,hp,rfl⟩
    simp [Issued.selectedGap,mem]

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
