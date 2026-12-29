import HassePacketSelection
import HasseProbeBatch
import HasseGapPrediction

/-! Use a single strict packet collection for all batches of
sample probes. A positive frequency check supplies the membership
and word hypotheses. No additional dispatch witnesses are required. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT Replay.Batch Probes
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def extend (ps : List ℕ) (want : ℕ → ℕ) (i : ℕ) :=
  if (ranges ps).any (fun r => decide (r.1 ≤ i ∧ i < r.2)) then 793 else want i

variable {I : Input} {xs : Issued.Ranges} {prior stop : ℕ} {ps : List ℕ}

private theorem extend_test (bound : ∀ p ∈ ps, p < 196) (a b : ℕ)
    (old : Issued.count stop xs = some prior)
    (pass : ∀ r ∈ ranges ps, r ∈ Issued.gaps stop xs ∧
      Tandem.checkInterval I a b (fun _ => 793) r = true)
    (want : ℕ → ℕ) :
    Tandem.checkRanges I a b (extend ps want) (xs ++ schedule ps) = true ↔
      Tandem.checkRanges I a b want xs = true := by
  have same (i : ℕ) (prev : Issued.Contains xs i) : extend ps want i = want i := by
    unfold extend
    split
    · rename_i hit
      obtain ⟨r,hr,h⟩ := List.any_eq_true.mp hit
      have miss : Issued.Contains (Issued.gaps stop xs) i :=
        ⟨r,(pass r hr).1,of_decide_eq_true h⟩
      exact ((((Issued.gaps_exact old).2 i).mp miss).2 prev).elim
    · rfl
  rw [Tandem.check_ranges,Tandem.check_ranges]
  constructor
  · intro all i prev
    rw [← same i prev]
    exact all i ((Issued.contains_append _ _ _).mpr (.inl prev))
  · intro good i hit
    rcases (Issued.contains_append _ _ _).mp hit with prev | more
    · rw [same i prev]
      exact good i prev
    · obtain ⟨⟨l,u⟩,mem,low,high⟩ := (inside bound i).mpr more
      have yes : (ranges ps).any (fun r => decide (r.1 ≤ i ∧ i < r.2)) = true :=
        List.any_eq_true.mpr ⟨(l,u),mem,decide_eq_true ⟨low,high⟩⟩
      rw [extend,ite_eq_left yes]
      exact (Tandem.check_interval I a b (fun _ => 793) l u).mp (pass _ mem).2 i low high

/-- Reuse retains full order and the old test's failure behavior,
even for an empty batch. The complete test still issues individual steps. -/
theorem reuse (skip depth : ℕ) (fits : stop ≤ pairedTicks I)
    (old : Issued.count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop) :
    ∃ u rows, GapPackets.collect I id skip depth stop (Issued.gaps stop xs) = some (u,rows) ∧
      Aligned I u ∧ u.acc.steps = stop ∧
      ∀ ps : List ℕ, (∀ p ∈ ps, p < 196) → ps.Nodup →
      GapPackets.confirms 793 rows (ranges ps) = true →
      let kept := GapPackets.without (ranges ps) rows
      let next := xs ++ schedule ps
      Issued.count stop next = some (prior + Issued.volume (ranges ps)) ∧
      (Issued.gaps stop next).length + ps.length = (Issued.gaps stop xs).length ∧
      kept.map Prod.fst = Issued.gaps stop next ∧
      (∀ d, kept.map GapPackets.block = (Reissue.replay I d stop (Issued.gaps stop next)).2) ∧
      ∀ (a b : ℕ) (want : ℕ → ℕ),
        (Tandem.completeRanges I a b stop (GapPackets.predict kept (extend ps want)) next =
          some (prior + Issued.volume (ranges ps)) ↔
          Tandem.credited I a b stop want xs = some prior) := by
  obtain ⟨u,rows,aligned,time,out,eq⟩ :=
    GapPackets.collect_spec I id skip depth stop _ fits (Issued.gaps_exact old).1
  rw [List.map_id] at out
  refine ⟨u,rows,out,aligned,time,?_⟩
  intro ps bound nd confirmed kept next
  have pass (a b : ℕ) := (GapPackets.confirms_iff eq fits (Issued.gaps_exact old).1
    793 a b (ranges ps)).mp confirmed
  obtain ⟨now,remaining,len⟩ := update bound nd old valid (fun p hp =>
    (pass 0 0 (lo p,hi p) (List.mem_map.mpr ⟨p,hp,rfl⟩)).1)
  have retained : kept.map GapPackets.decode = (Issued.gaps stop next).map (GapPackets.reference I) := by
    unfold next
    rw [remaining]
    exact GapPackets.without_eq eq (ranges ps)
  have order (d : ℕ) := GapPackets.ordered retained d fits (Issued.gaps_exact now).1
  refine ⟨now,len,(order 0).1,fun d => (order d).2,?_⟩
  intro a b want
  rw [GapPackets.complete_iff retained fits now]
  unfold next Tandem.credited
  rw [Bool.eq_iff_iff.mpr (extend_test bound a b old (pass a b) want),now,old]
  by_cases h : Tandem.checkRanges I a b want xs = true <;> simp [h]

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
