import HasseFinalCompletion
import HasseProbeCompletion

/-! One collection for sample probe 5 and all four final probes.
The old ledger, its gap count, reachability and the two packet
tests are hypotheses. No arithmetic prediction supplies a receipt. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Starting with the previous individual union, require the sample
frequency check, remove that interval, then require the ordered runs
of all four final interiors. Both checks use the original collection. -/
theorem five {I : Input} {stop : ℕ} {xs : Issued.Ranges}
    (skip depth : ℕ) (fits : stop ≤ pairedTicks I)
    (old : Issued.count stop xs = some 35471160792303790)
    (len : (Issued.gaps stop xs).length = 72983)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop) :
    ∃ u rows, GapPackets.collect I id skip depth stop (Issued.gaps stop xs) = some (u,rows) ∧
      Aligned I u ∧ u.acc.steps = stop ∧
      (GapPackets.confirms 793 rows (ProbeBatch.ranges [5]) = true →
       let rest := GapPackets.without (ProbeBatch.ranges [5]) rows
       accepts 4 rest = true →
       let kept := GapPackets.without (whole 4) rest
       let next := (xs ++ ProbeBatch.schedule [5]) ++ submitted 4
       Issued.count stop next = some 41586727182870237 ∧
       (Issued.gaps stop next).length = 72978 ∧
       kept.map Prod.fst = Issued.gaps stop next ∧
       (∀ d, kept.map GapPackets.block = (Reissue.replay I d stop (Issued.gaps stop next)).2) ∧
       ∀ (a b : ℕ) (want : ℕ → ℕ),
         Tandem.completeRanges I a b stop (lookup 4 kept (ProbeBatch.extend [5] want)) next =
           some 41586727182870237 ↔ Tandem.credited I a b stop want xs = some 35471160792303790) := by
  obtain ⟨u,rows,out,aligned,time,reuse⟩ := ProbeBatch.reuse skip depth fits old valid
  have order := (Issued.gaps_exact old).1
  have eq : rows.map GapPackets.decode = (Issued.gaps stop xs).map (GapPackets.reference I) := by
    obtain ⟨v,other,_,_,result,words⟩ := GapPackets.collect_spec I id skip depth stop _ fits order
    rw [List.map_id,out] at result
    rw [(Prod.mk.inj (Option.some.inj result)).2]
    exact words
  refine ⟨u,rows,out,aligned,time,?_⟩
  intro sample rest ok kept next
  have bound : ∀ p ∈ [5], p < 196 := by simp
  have nd : ([5] : List ℕ).Nodup := by simp
  have pass := (GapPackets.confirms_iff eq fits order 793 0 0 _).mp sample
  have holes (p : ℕ) (hp : p ∈ [5]) : (Probes.lo p,Probes.hi p) ∈ Issued.gaps stop xs :=
    (pass _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
  obtain ⟨now,remaining,size⟩ := ProbeBatch.update bound nd old valid holes
  have decoded : rest.map GapPackets.decode =
      (Issued.gaps stop (xs ++ ProbeBatch.schedule [5])).map (GapPackets.reference I) := by
    rw [remaining]
    exact GapPackets.without_eq eq (ProbeBatch.ranges [5])
  have safe : ∀ r ∈ xs ++ ProbeBatch.schedule [5], r.1 ≤ r.2 ∧ r.2 ≤ stop := by
    intro r hr
    rcases List.mem_append.mp hr with prev | more
    · exact valid r prev
    obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp more
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have last := (Probes.ends p (bound p hp)).2.le.trans (order.bounds (holes p hp)).2.2
    exact ⟨Probes.monotone p (Nat.le_succ j),
      (Probes.monotone p (Nat.succ_le_of_lt (List.mem_range.mp hj))).trans last⟩
  obtain ⟨total,left,spans,blocks⟩ := retain decoded fits now safe (le_refl 4) ok
  have value : 35471160792303790 + Issued.volume (ProbeBatch.ranges [5]) +
      Issued.volume (whole 4) = 41586727182870237 := by decide +kernel
  rw [value] at total
  refine ⟨total,?_,spans,blocks,?_⟩
  · rw [len] at size
    change (Issued.gaps stop (xs ++ ProbeBatch.schedule [5])).length + 1 = 72983 at size
    unfold next
    omega
  · intro a b want
    have earlier := (reuse [5] bound nd sample).2.2.2.2 a b want
    rw [GapPackets.complete_iff decoded fits now] at earlier
    have both := completion decoded fits now safe (le_refl 4) ok a b (ProbeBatch.extend [5] want)
    rw [value] at both
    exact both.trans earlier

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
