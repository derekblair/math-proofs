import HasseEntryScale

/-! Compute the durations of three consecutive *placed* subflows.
The empty-core branch uses only scalar arithmetic. No run of a point
solver or construction of a pair-width word is needed. Nonempty
cores can still require large grid computations. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

structure Durations where
  grid : ℕ
  production : ℕ
  reconstruction : ℕ

def durations (I : Input) (d : Cut) : Durations :=
  let h := (Exec.core I).length
  let g := if h = 0 then entryGridTicks I.n else
    gridFixed h I.n + Layout.gridVisits h I.n (Minor.compactInspection (Layout.width h I.n))
  let r := if h = 0 then
    Lagrange.positiveTicks (I.n+49) (Reader.pairWidth 0 I.n) (Points.interpWidth I.n)
    else suffixTicks I
  let total := if h = 0 then antichainInterpolation I.n else interpolationTicks I d.index
  ⟨g, total - r - g, r⟩

private theorem prices (I : Input) (d : Cut) (valid : Valid I d) :
    durations I d =
      ⟨gridDuration I d, recordDuration I d - gridDuration I d, suffixTicks I⟩ := by
  have split := literalCost_split I d valid
  dsimp only [durations]
  by_cases zero : (Exec.core I).length = 0
  · have grid : gridDuration I d = entryGridTicks I.n := by
      rw [gridDuration_eq, zero, gridTicks_compact, Minor.zero_grid_visits, zero_grid] <;> rfl
    have back : suffixTicks I =
        Lagrange.positiveTicks (I.n+49) (Reader.pairWidth 0 I.n) (Points.interpWidth I.n) := by
      rw [suffixTicks, reconstructionTicks, zero, Reader.zero_node_count] <;> rfl
    rw [literalCost_eq (empty_clock I zero) valid, zero_interpolation I zero,
      antichain_interpolation] at split
    simp only [ite_eq_left zero]
    rw [← grid, ← back, split, Nat.add_sub_cancel]
  · rw [literalCost_eq (interpolation_clock I) valid] at split
    change interpolationTicks I d.index = _ at split
    simp only [ite_eq_right zero]
    rw [split, Nat.add_sub_cancel, gridDuration_eq,
      gridTicks_compact]

private theorem first_duration {p q : Flow Bus} {s t u : Store Bus} {n a : ℕ}
    (all : Runs (.seq p q) s u n) (first : Runs p s t a) :
    Runs q t u (n-a) := by
  have same {v : Store Bus} {b : ℕ} (left : Runs p s v b) : b = a := by
    have placed : Placed (Replay.standalone p) p some none := fun _ => rfl
    have stop (w : Store Bus) : Trace (Replay.standalone p) (some none) w none w 1 :=
      .step rfl .refl
    exact Nat.add_left_cancel
      (((left.trace placed).append (stop v)).halt_length ((first.trace placed).append (stop t)))
  cases all with
  | seq left right =>
    rw [same left, Nat.add_sub_cancel_left, ← left.same_end first]
    exact right

theorem duration_runs (I : Input) (d : Cut) (valid : Valid I d) :
    ∃ s t, Runs (Layout.gridOf layout) (before I d) s (durations I d).grid ∧
      Runs (mounted prepare pairedSample) s t (durations I d).production ∧
      Runs reconstruct t (afterCall I d) (durations I d).reconstruction := by
  obtain ⟨_, front, back⟩ := observeRecords_spec I d valid
  have grid := (gridDuration_spec I d).2
  rw [prices I d valid]
  exact ⟨_, _, grid, first_duration (q := mounted prepare pairedSample) front grid, back⟩

end HasseCounting.Stack.SampleSweep.Segment
