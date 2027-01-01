import HasseGapConstant
import HasseMiddleProbes
import HasseUnitPacketRun

/-! Compare three calculations at the same absolute clocks. Acceptance
of the unit packets at dispatch implies the numerical frequency test in
the middle cycle and the corresponding bin of the full gap survey. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapFrequency
open HasseVertexCoverFPT Replay.Batch DivisionGaps.Probes
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {s u q : Active} {v : File Bus} {t : Tile} {fuel m : ℕ}

theorem cycle_count (entry : Aligned I q) (ok : MiddleCycle.discover q fuel m = some (v,t))
    (z a b : ℕ) (left : q.acc.steps ≤ a) (order : a ≤ b) (right : b ≤ q.acc.steps+t.ticks) :
    t.countBetween z (a-q.acc.steps) (b-q.acc.steps) = occurrences I (a,b) z := by
  rw [MiddleCycle.frequency entry ok z (a-q.acc.steps) (b-q.acc.steps)
    (Nat.sub_le_sub_right order _) (by omega),Nat.add_sub_of_le left,
    show b-q.acc.steps-(a-q.acc.steps) = b-a by omega,occurrences]

/-- The word count is a conclusion. The required alignment, packet
acceptance and cycle discovery still refer to the live program. -/
theorem sample_hits (p : ℕ) (bound : p < 196) (aligned : Aligned I s)
    (dispatch : s.acc.steps = DivisionGaps.Probes.start p)
    (pass : UnitPackets.check DivisionGaps.pad s = some u)
    (entry : Aligned I q) (ok : MiddleCycle.discover q fuel m = some (v,t))
    (time : q.acc.steps = MiddleCycle.sampleStart p) (size : t.ticks = MiddleCycle.sampleLength) :
    t.countBetween 793 (lo p-q.acc.steps) (hi p-q.acc.steps) = hi p-lo p := by
  obtain ⟨l,o,r⟩ := MiddleCycle.sample_bounds p bound
  rw [← time,← size] at r
  have fits := (MiddleCycle.live entry ok).1.le.trans_eq (paired_log I).2
  rw [MiddleCycle.clock] at fits
  rw [cycle_count entry ok 793 (lo p) (hi p) (time.le.trans l) o.le r]
  exact (full_iff 793 0 0 (r.trans fits)).mpr (UnitPackets.probes p bound aligned dispatch pass 0 0)

theorem sample_bin (p : ℕ) (bound : p < 196) (aligned : Aligned I s)
    (dispatch : s.acc.steps = DivisionGaps.Probes.start p)
    (pass : UnitPackets.check DivisionGaps.pad s = some u)
    {keys : List ℕ} (key : 793 ∈ keys) (depth : ℕ) {stop : ℕ} {xs : Issued.Ranges}
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs) (hole : (lo p,hi p) ∈ xs) :
    ∃ row, ((lo p,hi p),row) ∈ (survey I keys depth stop xs).2 ∧ (793,hi p-lo p) ∈ row :=
  (constant_iff key depth 0 0 fits order hole).mpr (UnitPackets.probes p bound aligned dispatch pass 0 0)

/-- Numerical differences of the scheduled intervals only. -/
theorem division_sizes :
    DivisionGaps.total 20 = 8154498602888735 ∧
    DivisionGaps.total 20 - DivisionGaps.total 16 = 1630899720582923 ∧
    DivisionGaps.total 49 - DivisionGaps.total 20 = 11824022974268419 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapFrequency
