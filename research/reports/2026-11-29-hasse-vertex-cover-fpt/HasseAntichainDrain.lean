import HasseDrainHalt
import HasseAntichainClock
import HassePairedSchedule

/-! On an empty core the paired program still interpolates. Its
entire last loop fits in a small replay, including at n = 0. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem marks (I : Input) (h : (Exec.core I).length = 0) :
    I.n + 49 = (Reader.retained I).length := by
  rw [← Reader.tableNodes_eq, h, Reader.zero_node_count] <;> rfl

theorem antichain_drain_trial (I : Input) (h : (Exec.core I).length = 0) (d : Cut)
    (hd : d.index = 0) (fuel : ℕ) :
    drainTrial I d (antichainInterpolation I.n) (I.n+49) fuel =
      Replay.flowTrial pairedInterpolation (callCells I d) fuel := by
  have mem : d.index ∈ Loop.indices I := by simp [zero_indices I h, hd]
  rw [Loop.indices, List.mem_filter, List.mem_range] at mem
  have valid : Valid I d := mem
  refine drain_trial I d valid ?_ (marks I h).le fuel
  exact (literalCost_eq (empty_clock I h) valid).trans
    ((zero_interpolation I h).trans (antichain_interpolation I.n))

/-- The ordinary check supplies a visit to the paired program. There
is no such visit in the adaptive shortcut. -/
theorem antichain_drain_header (I : Input) (h : (Exec.core I).length = 0) (d : Cut)
    {last : ℕ} {word : List Bool} (ok : check pairedSite I word 0 last [d] = true)
    (fuel : ℕ) :
    Replay.view pairedCode (fuel + (antichainPaired I.n - (I.n+49+1+last))) (some .header)
      (Replay.initial Private (encodeInput I)) = drainView pairedSite I d (I.n+49) fuel :=
  drain_header [] d ok (paired_reaches I) ((paired_time I).trans (zero_clocks I h).1)
    (marks I h).le fuel

/-- Search only the paired program, including on inputs where the
adaptive schedule would have no cuts. -/
def pairedDrain (I : Input) (ordinary ticks r fuel : ℕ) : Option Schedule :=
  (discover pairedSite I 0 ordinary).bind fun w =>
    drainScheduled pairedSite I w ticks r fuel

theorem paired_drain (I : Input) {r : ℕ} (hr : r ≤ (Reader.retained I).length) (fuel : ℕ) :
    pairedDrain I (outsideTicks I) (pairedTicks I) r fuel = literal pairedCode I fuel := by
  obtain ⟨w, _, _, ok, _, found⟩ := paired_schedule I
  rw [pairedDrain, found, ite_eq_left (le_refl (outsideTicks I))]
  exact drain_scheduled w ok (paired_reaches I) (paired_time I) hr fuel

/-- Neither a successful segment check nor a duration is a premise.
Both prices and the size of the whole last loop depend on n alone. -/
theorem antichain_drain_exact (I : Input) (h : (Exec.core I).length = 0) (fuel : ℕ) :
    pairedDrain I (zeroOutside I.n) (antichainPaired I.n) (I.n+49) fuel =
      literal pairedCode I fuel := by
  rw [← zero_outside I h, ← (zero_clocks I h).1]
  exact paired_drain I (marks I h).le fuel

end HasseCounting.Stack.SampleSweep.Segment
