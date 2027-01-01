import HasseDispatchCredit
import HasseGapPrediction

/-! Generate one set of receipts before any first probes are filled.
For every prefix of those probes, reuse the retained receipts to
predict exactly the remaining gaps. The two-cursor test itself
still issues every position. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem reuse {I : Input} {stop prior : ℕ} {xs : Issued.Ranges}
    (skip depth : ℕ) (fits : stop ≤ pairedTicks I) (size : Issued.count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop) :
    ∃ u rows, GapPackets.collect I id skip depth stop (Issued.gaps stop xs) = some (u,rows) ∧
      Aligned I u ∧ u.acc.steps = stop ∧
      ∀ n ≤ 49, Dispatches I n → (∀ k < n, (left k,right k) ∈ Issued.gaps stop xs) →
      ∀ (a b : ℕ) (want : ℕ → ℕ), (∀ i, Issued.Contains (windows n) i → want i = 793) →
        (Tandem.completeRanges I a b stop (GapPackets.predict (GapPackets.retain n rows) want)
          (xs ++ windows n) = some (prior+total n) ↔
         Tandem.credited I a b stop want xs = some prior) := by
  obtain ⟨u,rows,aligned,time,out,eq⟩ :=
    GapPackets.collect_spec I id skip depth stop _ fits (Issued.gaps_exact size).1
  rw [List.map_id] at out
  refine ⟨u,rows,out,aligned,time,?_⟩
  intro n le checks holes a b want predict
  have retained := GapPackets.retain_eq eq le size valid holes
  exact (GapPackets.complete_iff retained fits (gain le size valid holes) a b want).trans
    (checks.credit_iff le a b fits size valid holes want predict)

/-- Arithmetic for the whole first-probe schedule, without a claim
of execution. The two baseline counts are for different stops. -/
theorem full_sizes :
    total 49 - total 30 = 7746773672802939 ∧
    10774942801809565 + total 49 = 30753464378966719 ∧
    10774942933272340 + total 49 = 30753464510429494 ∧
    49 * 32 = 1568 ∧ 49 * 21 - 49 = 980 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
