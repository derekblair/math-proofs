import HasseDivisionCredit
import HasseUnitPacketRun

/-! Derive the survey evidence from checks at sample dispatches.
A successful dispatch covers four probes. The first probe in each
sample also has a schedule of individual bit tests. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open HasseVertexCoverFPT Replay.Batch Replay.Batch.Issued
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def Dispatches (I : Input) (n : ℕ) : Prop :=
  ∀ k < n, ∃ s u : Active, Aligned I s ∧ s.acc.steps = entry k ∧
    UnitPackets.check pad s = some u

variable {I : Input} {n p stop prior : ℕ} {xs : Ranges} {keys : List ℕ}

theorem Dispatches.interval (checks : Dispatches I n) (le : n ≤ 49) (lt : p < 4*n)
    (a b : ℕ) :
    Tandem.checkInterval I a b (fun _ => 793) (Probes.lo p,Probes.hi p) = true := by
  obtain ⟨s,u,aligned,clock,pass⟩ := checks (p/4) (by omega)
  exact UnitPackets.probes p (by omega) aligned clock pass a b

theorem Dispatches.bin (checks : Dispatches I n) (le : n ≤ 49) (lt : p < 4*n)
    (key : 793 ∈ keys) (depth : ℕ) (fits : stop ≤ pairedTicks I)
    (order : Spaced 0 stop xs) (hole : (Probes.lo p,Probes.hi p) ∈ xs) :
    ∃ row, ((Probes.lo p,Probes.hi p),row) ∈ (GapFrequency.survey I keys depth stop xs).2 ∧
      (793,Probes.hi p-Probes.lo p) ∈ row := by
  exact (GapFrequency.constant_iff key depth 0 0 fits order hole).mpr (checks.interval le lt 0 0)

/-- No assumption about frequencies, probe-entry states or the
outcome of the prior prediction test. The latter is still required
for a positive result, in either schedule. -/
theorem Dispatches.credit_iff (checks : Dispatches I n) (le : n ≤ 49) (a b : ℕ)
    (fits : stop ≤ pairedTicks I) (size : Replay.Batch.Issued.count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (holes : ∀ k < n, (left k,right k) ∈ gaps stop xs)
    (want : ℕ → ℕ) (predict : ∀ i, Contains (windows n) i → want i = 793) :
    Tandem.credited I a b stop want (xs ++ windows n) = some (prior+total n) ↔
      Tandem.credited I a b stop want xs = some prior := by
  have key : 793 ∈ [793] := by simp
  rw [combined_iff le key 0 a b fits size valid holes want predict]
  refine ⟨And.left,fun old => ⟨old,?_⟩⟩
  intro k lt
  obtain ⟨lo,hi,_⟩ := Probes.first k (lt.trans_le le)
  rw [← lo,← hi]
  exact checks.bin (p := 4*k) le (by omega) key 0 fits (gaps_exact size).1 (by rw [lo,hi]; exact holes k lt)

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
