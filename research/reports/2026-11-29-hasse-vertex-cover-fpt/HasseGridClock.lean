import HasseFlowSupport
import HasseRootClock

/-! The original grid has the same clock in every call with the same
two dimensions. Only the recursive runs still need a separate clock
per order on a nonempty core. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

/-- The two inputs, the shared layout outputs and the private grid stacks. -/
def gridPort : Bus → Bool
  | .size | .work (.grid _) => true
  | .work (.reg .core) | .work (.reg .grid) | .work (.reg .mask)
  | .work (.reg .z) | .work (.reg .a) | .work (.reg .b)
  | .work (.reg .d) | .work (.reg .e) => true
  | _ => false

theorem grid_support : (Layout.gridOf layout).onStacks gridPort = true := by
  rfl

def gridCells (h n : ℕ) : Replay.Cells Bus :=
  [(layout .Nv, unary n), (layout .H, unary h)]

theorem gridCells_input (h n : ℕ) :
    Layout.Input layout h n (Replay.store (gridCells h n)) := by
  refine ⟨rfl, rfl, ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  simp [gridCells, Replay.store, mount.inj.ne hx.1, mount.inj.ne hx.2]

private theorem grid_steps (h n : ℕ) :
    ∃ t m, m ≤ Layout.gridOfCost h n ∧
      Runs (Layout.gridOf layout) (Replay.store (gridCells h n)) t m := by
  have hs := gridCells_input h n
  have run := (Layout.sizes_runs mount.inj hs).seq
    (Layout.gridMask_runs mount.inj (Layout.start_of_sizes mount.inj hs))
  obtain ⟨m, le, steps⟩ := run
  exact ⟨_, m, le, steps⟩

theorem gridCells_reach (h n : ℕ) :
    Reaches (Replay.flowTrial (Layout.gridOf layout) (gridCells h n)) := by
  obtain ⟨_, _, _, run⟩ := grid_steps h n
  exact reaches_of_cutoff (Replay.flowTrial_cutoff run rfl)

/-- Measure the unmodified grid without constructing any poset, order,
accumulator or census. The private final halt is discounted. -/
def observeGrid (h n : ℕ) :=
  doubling (Replay.flowTrial (Layout.gridOf layout) (gridCells h n)) (gridCells_reach h n)

def gridTicks (h n : ℕ) := (observeGrid h n).result.1

theorem observeGrid_spec (h n : ℕ) :
    FirstBudget (observeGrid h n) (gridTicks h n) ∧
    gridTicks h n ≤ Layout.gridOfCost h n ∧
    Runs (Layout.gridOf layout) (Replay.store (gridCells h n))
      (observeGrid h n).result.2 (gridTicks h n) := by
  obtain ⟨s, m, le, run⟩ := grid_steps h n
  have spec := doubling_spec (gridCells_reach h n) (Replay.flowTrial_cutoff run rfl)
  have eq : (observeGrid h n).result = (m, s) := spec.1
  rw [gridTicks, eq]
  exact ⟨spec.2, le, run⟩

/-- Restore the seven caller stacks. The frame rule preserves the
number of transitions even for a tuple which the caller would skip. -/
theorem gridDuration_eq (I : Input) (d : Cut) :
    gridDuration I d = gridTicks (Exec.core I).length I.n := by
  have avoid (x : Bus) (hx : gridPort x = false) : (Layout.gridOf layout).Avoids x :=
    Flow.avoids_of_onStacks hx _ grid_support
  have run := (observeGrid_spec (Exec.core I).length I.n).2.2
  have r1 := (run.frame (avoid (.work .acc) rfl) (enc (Points.interpWidth I.n) d.acc)).1
  have r2 := (r1.frame (avoid (loop .core) rfl) (ulist (Odometer.ids (Exec.core I)))).1
  have r3 := (r2.frame (avoid (loop .word) rfl) (ulist (Loop.tuple I d.index))).1
  have r4 := (r3.frame (avoid (loop .bound) rfl) (unary ((Exec.core I).length-1))).1
  have r5 := (r4.frame (avoid (loop .table) rfl) (comparisonBits I)).1
  have r6 := (r5.frame (avoid (.work .wd) rfl) (unary (Points.interpWidth I.n))).1
  have r7 := (r6.frame (avoid (loop .census) rfl) (ulist (Loop.roundCensus I d.index))).1
  have eq := (doubling_spec (grid_reaches I d) (Replay.flowTrial_cutoff (v := callCells I d) r7 (by
    rw [callCells_eq]
    funext x
    cases x with
    | work v =>
      cases v with
      | reg u => cases u <;> rfl
      | loop u => cases u <;> rfl
      | _ => rfl
    | _ => rfl))).1
  rw [gridDuration, eq]

def sharedTicks (h n : ℕ) :=
  gridTicks h n + rootFixed h n + reconstructionTicks h n

theorem call_roots (I : Input) (d : Cut) (valid : Valid I d)
    (pos : 0 < (Exec.core I).length) :
    literalCost I d = (rootTimes I d).sum + sharedTicks (Exec.core I).length I.n := by
  rw [literalCost_split I d valid, record_roots I d valid pos, rootVariable,
    gridDuration_eq, sharedTicks, suffixTicks]
  omega

/-- The grid is paid once per order even though a single measurement
suffices to account for all copies. -/
theorem shared_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map fun d => (rootTimes I d).sum).sum +
        (Exec.candidates I).card * sharedTicks (Exec.core I).length I.n ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I := by
  refine literal_times_common I pos lt (fun d => (rootTimes I d).sum)
    (sharedTicks (Exec.core I).length I.n) ?_
  intro d valid
  have run := literalCost_clock I d valid
  rw [call_roots I d valid pos] at run
  exact run

end HasseCounting.Stack.SampleSweep.Segment
