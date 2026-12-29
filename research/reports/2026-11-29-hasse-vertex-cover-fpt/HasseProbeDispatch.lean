import HasseSelectionOrder
import HasseProbeOrder
import HasseProbeLedger
import HasseUnitPacketRun

/-! One strict unit-division run per selected sample supplies all its
probe words. With those runs the ordered check needs only the exact
whole gaps, not a separate successful frequency test at each restart. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def Dispatched (I : Input) (k : ℕ) :=
  ∃ s u, Aligned I s ∧ s.acc.steps = entry k ∧ UnitPackets.check pad s = some u

variable {I : Input} {limit m n : ℕ} {cuts : Issued.Ranges}

theorem dispatch_iff {rows : List GapPackets.Receipt}
    (eq : rows.map GapPackets.decode = cuts.map (GapPackets.reference I))
    (fits : limit ≤ pairedTicks I) (order : Issued.Spaced 0 limit cuts)
    (le : m ≤ n) (last : n ≤ 147)
    (runs : m < n → ∀ k, m/3 ≤ k → 3*k < n → Dispatched I k) :
    (∃ kept, GapPackets.removeOrdered 793 rows (ranges (segment m n)) = some kept) ↔
      ∀ p ∈ segment m n, (Probes.lo p,Probes.hi p) ∈ cuts := by
  rw [GapPackets.removeOrdered_iff eq fits order 793 0 0]
  constructor
  · rintro ⟨sub,_⟩ p hp
    exact sub.subset (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro holes
    refine ⟨in_order le last order holes,?_⟩
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have bound := ((segment_spec le last).2.2.1 p hp).2.1
    have sample : m < n ∧ m/3 ≤ p/4 ∧ 3*(p/4) < n := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      have := List.mem_range.mp hj
      unfold number
      omega
    obtain ⟨s,u,aligned,clock,ok⟩ := runs sample.1 (p/4) sample.2.1 sample.2.2
    exact UnitPackets.probes p bound aligned clock ok 0 0

/-- Construct the sample table from the header. Its stop can precede
the global stop used by resume. No full complement table is needed. -/
theorem from_dispatch (skip depth : ℕ)
    (fits : limit ≤ pairedTicks I) (order : Issued.Spaced 0 limit cuts)
    (le : m ≤ n) (last : n ≤ 147)
    (runs : m < n → ∀ k, m/3 ≤ k → 3*k < n → Dispatched I k)
    (holes : ∀ p ∈ segment m n, (Probes.lo p,Probes.hi p) ∈ cuts) :
    ∃ u rows kept, GapPackets.collect I id skip depth limit cuts = some (u,rows) ∧
      Aligned I u ∧ u.acc.steps = limit ∧
      rows.map GapPackets.decode = cuts.map (GapPackets.reference I) ∧
      GapPackets.removeOrdered 793 rows (ranges (segment m n)) = some kept := by
  obtain ⟨u,rows,aligned,time,out,eq⟩ := GapPackets.collect_spec I id skip depth limit cuts fits order
  rw [List.map_id] at out
  obtain ⟨kept,ok⟩ := (dispatch_iff eq fits order le last runs).mpr holes
  exact ⟨u,rows,kept,out,aligned,time,eq,ok⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
