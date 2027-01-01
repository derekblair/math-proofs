import HasseProbeInverse
import HasseProbeLedger

/-! The ordered sample table suffices to identify the compiled edge at
any freshly assigned bit pair. No second read of a live band is needed. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem ownership {ps : List ℕ} (bound : ∀ p ∈ ps, p < 196) (i : ℕ) :
    Issued.Contains (schedule ps) i ↔
      ∃ p ∈ ps, ∃ x, Probes.direct i = some (p,x) := by
  rw [← inside bound i]
  constructor
  · rintro ⟨r,mem,span⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    have h := bound p hp
    refine ⟨p,hp,Probes.directLane p i,(Probes.direct_spec _ _ _).mpr ⟨h,?_⟩⟩
    exact (Probes.locate_some p i h _).mp (Probes.direct_hit h span)
  · rintro ⟨p,hp,x,found⟩
    obtain ⟨h,read⟩ := (Probes.direct_spec i p x).mp found
    refine ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    by_contra miss
    have bad := (Probes.locate_none p i h).mpr miss
    rw [(Probes.locate_some p i h x).mpr read] at bad
    contradiction

theorem compiled {I : Input} {rows kept : List GapPackets.Receipt}
    {cuts : Issued.Ranges} {limit m n k i : ℕ}
    (eq : rows.map GapPackets.decode = cuts.map (GapPackets.reference I))
    (fits : limit ≤ pairedTicks I) (order : Issued.Spaced 0 limit cuts)
    (pass : GapPackets.removeOrdered 793 rows (ranges (segment m n)) = some kept)
    (le : m ≤ k) (hi : k ≤ n) (last : n ≤ 147)
    (hit : Issued.Contains (schedule (segment m k)) i) (depth : ℕ) :
    (∃! q : ℕ × Lane, q.1 ∈ segment m k ∧ q.1 < 196 ∧ Probes.Reads q.1 i q.2) ∧
    ∃ x, inspectAt I depth i = some x ∧ CompiledAt I i x ∧
      x.code = 793 ∧ x.result.2.2.map Prod.snd = [1,1,3,3] := by
  have props := (segment_spec le (hi.trans last)).2.2.1
  obtain ⟨p,hp,lane,found⟩ := (ownership (fun p h => (props p h).2.1) i).mp hit
  obtain ⟨lt,read⟩ := (Probes.direct_spec i p lane).mp found
  refine ⟨⟨(p,lane),⟨hp,lt,read⟩,?_⟩,?_⟩
  · rintro ⟨j,y⟩ ⟨_,bound,other⟩
    exact Option.some.inj (((Probes.direct_spec i j y).mpr ⟨bound,other⟩).symm.trans found)
  · have span : Probes.lo p ≤ i ∧ i < Probes.hi p := by
      by_contra miss
      have bad := (Probes.locate_none p i lt).mpr miss
      rw [(Probes.locate_some p i lt lane).mpr read] at bad
      contradiction
    have test := (selection eq fits order pass).2 k hi depth depth
      (Probes.lo p,Probes.hi p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have word := (Tandem.check_interval I depth depth _ _ _).mp test.2 i span.1 span.2
    have room := (order.bounds test.1).2.2.trans fits
    obtain ⟨x,atStep,step,actual⟩ := inspect_compiled I depth i (span.2.trans_le room)
    have code := Option.some.inj (actual.symm.trans word)
    refine ⟨x,atStep,step,code,?_⟩
    have rev : (x.result.2.2.map Prod.snd).reverse = [3,3,1,1] := by
      apply Replay.Actions.number_injective
      exact code
    rewrite [← List.reverse_reverse (x.result.2.2.map Prod.snd),rev]
    rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
