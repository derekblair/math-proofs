import HassePointClock

/-! Split production into the original grid, a shared charge and a
list of point durations. These are times of the unmodified program.
Running the observers themselves is a separate computation. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def productionCharge (h n : ℕ) :=
  cleanCost h n + (prepareTicks h n + sweepTicks h n)

private theorem grid_run (I : Input) (d : Cut) :
    RunsLE (Layout.gridOf layout) (before I d)
      (wire.embed (before I d) (loaded (context I d.index) (limit I) (bit I d.index)))
      (Layout.gridOfCost (Exec.core I).length I.n) := by
  have clear : ∀ x ∈ scratch, parked I d x = [] := by
    intro x hx
    rcases (scratch_mem x).mp hx with ⟨u, _, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rfl
  have grid := Points.grid_round loop_inj mount I d.index (Points.interpWidth I.n)
    (parked I d) clear
  rw [initial I d.index (parked I d) clear, Points.pick_length, vertex_card] at grid
  exact grid

theorem grid_reaches (I : Input) (d : Cut) :
    Reaches (Replay.flowTrial (Layout.gridOf layout) (callCells I d)) := by
  obtain ⟨_, _, run⟩ := grid_run I d
  exact reaches_of_cutoff (Replay.flowTrial_cutoff run (callCells_eq I d))

def gridDuration (I : Input) (d : Cut) :=
  (doubling (Replay.flowTrial (Layout.gridOf layout) (callCells I d))
    (grid_reaches I d)).result.1

theorem gridDuration_spec (I : Input) (d : Cut) :
    gridDuration I d ≤ Layout.gridOfCost (Exec.core I).length I.n ∧
    Runs (Layout.gridOf layout) (before I d)
      (wire.embed (before I d) (loaded (context I d.index) (limit I) (bit I d.index)))
      (gridDuration I d) := by
  obtain ⟨_, bound, run⟩ := grid_run I d
  have eq := (doubling_spec (grid_reaches I d)
    (Replay.flowTrial_cutoff run (callCells_eq I d))).1
  rw [gridDuration, eq]
  exact ⟨bound, run⟩

/-- Only the grid and the original point kernels require literal runs.
The other terms use arithmetic on the dimensions and the retained nodes. -/
def variableTicks (I : Input) (d : Cut) :=
  gridDuration I d + (pointTimes I d).sum

theorem production_exact (I : Input) (d : Cut) (valid : Valid I d) :
    Runs recordFlow (before I d)
      (wire.embed (before I d)
        (output (context I d.index) (width I) (Reader.retained I) (numerator I d.index)))
      (variableTicks I d + productionCharge (Exec.core I).length I.n) := by
  let u := context I d.index
  have cleanRun := clean_runs u (limit I) (bit I d.index)
  have prep := prepare_exact u (limit I) (bit I d.index)
  have solve := pairedSweep_exact I d valid
  have all := invoke_exact (.seq clean (.seq prepare pairedSweep))
    (Sum.inl (Sum.inl (Sum.inl ()))) rfl wire (before I d)
    (cleanRun.seq (prep.seq solve))
  refine ((gridDuration_spec I d).2.seq all).congr rfl ?_
  change gridDuration I d + (cleanCost (Exec.core I).length I.n +
    (prepareTicks (Exec.core I).length I.n +
      (sweepTicks (Exec.core I).length I.n + (pointTimes I d).sum))) = _
  unfold variableTicks productionCharge
  omega

theorem recordDuration_eq (I : Input) (d : Cut) (valid : Valid I d) :
    recordDuration I d = variableTicks I d + productionCharge (Exec.core I).length I.n := by
  have eq := (doubling_spec (record_reaches I d valid)
    (Replay.flowTrial_cutoff (production_exact I d valid) (callCells_eq I d))).1
  rw [recordDuration, dite_eq_left valid, observeRecords, eq]

/-- A solver log suffices to bracket the record time, even without
replaying the grid. The interval width is independent of the kernel. -/
theorem record_interval (I : Input) (d : Cut) (valid : Valid I d) :
    let a := (pointTimes I d).sum + productionCharge (Exec.core I).length I.n
    a ≤ recordDuration I d ∧
      recordDuration I d ≤ a + Layout.gridOfCost (Exec.core I).length I.n := by
  have bound := (gridDuration_spec I d).1
  rw [recordDuration_eq I d valid, variableTicks]
  constructor <;> omega

def commonTicks (I : Input) :=
  productionCharge (Exec.core I).length I.n + suffixTicks I

theorem production_clock (I : Input) :
    Clock I (fun d => variableTicks I d + commonTicks I) := by
  intro d valid
  have run := record_clock I d valid
  change Runs pairedInterpolation (before I d) (afterCall I d) (recordDuration I d + suffixTicks I) at run
  rw [recordDuration_eq I d valid, Nat.add_assoc] at run
  exact run

/-- The shared part now includes the grid cleanup, pair width,
record handling and reconstruction, each paid once per valid order. -/
theorem production_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map (variableTicks I)).sum + (Exec.candidates I).card * commonTicks I ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I :=
  literal_times_common I pos lt (variableTicks I) (commonTicks I) (production_clock I)

end HasseCounting.Stack.SampleSweep.Segment
