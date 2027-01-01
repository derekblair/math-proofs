import HasseReconstructionTime
import HasseCallClock

/-! Measure only through the last sample record. The remainder of each
call has one common time, even across different censuses and subtotals.
The two parts account for the actual production flows in sequence. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def recordFlow : Flow Bus :=
  .seq (Layout.gridOf layout) (mounted prepare pairedSample)

def reconstruct : Flow Bus :=
  Lagrange.lagrangeFlow lag (.work .wd) (.work .out)

def suffixTicks (I : Input) := reconstructionTicks (Exec.core I).length I.n

/-- The grid test and mounted solver finish before the first width
copy in the Lagrange routine. Keep the actual store between them. -/
theorem record_drain (I : Input) (d : Cut) (valid : Valid I d) :
    ∃ t s, Runs recordFlow (before I d) s t ∧
      FinalDrain (lag .kn) (Reader.retained I).length reconstruct s (afterCall I d)
        (suffixTicks I) := by
  have clear : ∀ x ∈ scratch, parked I d x = [] := by
    intro x hx
    rcases (scratch_mem x).mp hx with ⟨u, _, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rfl
  obtain ⟨g, _, grid⟩ :=
    Points.grid_round loop_inj mount I d.index (Points.interpWidth I.n) (parked I d) clear
  obtain ⟨s, _, ⟨u, _, build⟩, finish⟩ :=
    Points.pointsOf_split (stage pairedPrograms) I d.index valid.1 valid.2 (parked I d) clear rfl
  have value : ConvolutionReplay.sparseValue (Points.order I d.index) =
      Cons.interpNat (Points.order I d.index) := by
    apply Nat.cast_injective (R := ℚ)
    rw [ConvolutionReplay.sparseValue_eq, ConvolutionReplay.orderValue_eq, Cons.interpNat_eq]
    simp only [Cons.tally_census]
  rw [reconstruction_eq I d.index valid.2] at finish
  refine ⟨g+u, s, grid.seq build, ?_⟩
  rw [afterCall, resultWord, value]
  exact finish

theorem record_split (I : Input) (d : Cut) (valid : Valid I d) :
    ∃ t s, Runs recordFlow (before I d) s t ∧
      Runs reconstruct s (afterCall I d) (suffixTicks I) := by
  obtain ⟨t, s, front, back⟩ := record_drain I d valid
  exact ⟨t, s, front, back.run⟩

theorem record_reaches (I : Input) (d : Cut) (valid : Valid I d) :
    Reaches (Replay.flowTrial recordFlow (callCells I d)) := by
  obtain ⟨_, _, run, _⟩ := record_split I d valid
  exact reaches_of_cutoff (Replay.flowTrial_cutoff run (callCells_eq I d))

/-- Run the original grid and all original sample solves. The private
halt used by the standalone observer costs no controller transition. -/
def observeRecords (I : Input) (d : Cut) (valid : Valid I d) : Observation (ℕ × Store Bus) :=
  doubling (Replay.flowTrial recordFlow (callCells I d)) (record_reaches I d valid)

def recordDuration (I : Input) (d : Cut) : ℕ :=
  if h : Valid I d then (observeRecords I d h).result.1 else 0

theorem observeRecords_spec (I : Input) (d : Cut) (valid : Valid I d) :
    let s := (observeRecords I d valid).result.2
    FirstBudget (observeRecords I d valid) (recordDuration I d) ∧
      Runs recordFlow (before I d) s (recordDuration I d) ∧
      Runs reconstruct s (afterCall I d) (suffixTicks I) := by
  obtain ⟨t, s, run, finish⟩ := record_split I d valid
  have spec := doubling_spec (record_reaches I d valid)
    (Replay.flowTrial_cutoff run (callCells_eq I d))
  have eq : (observeRecords I d valid).result = (t, s) := spec.1
  simp only [recordDuration, dite_eq_left valid, eq]
  exact ⟨spec.2, run, finish⟩

private theorem regroup {p q r : Flow Bus} {s t u : Store Bus} {a b : ℕ}
    (front : Runs (.seq p q) s t a) (back : Runs r t u b) :
    Runs (.seq p (.seq q r)) s u (a+b) := by
  cases front with
  | seq left right => exact (left.seq (right.seq back)).congr rfl (Nat.add_assoc ..).symm

theorem record_clock (I : Input) : Clock I (fun d => recordDuration I d + suffixTicks I) := by
  intro d valid
  obtain ⟨_, front, back⟩ := observeRecords_spec I d valid
  exact regroup (p := Layout.gridOf layout) (q := mounted prepare pairedSample) front back

theorem literalCost_split (I : Input) (d : Cut) (valid : Valid I d) :
    literalCost I d = recordDuration I d + suffixTicks I :=
  literalCost_eq (record_clock I) valid

private theorem sum_cost (cost : Cut → ℕ) (common : ℕ) (ds : List Cut) :
    (ds.map (fun d => cost d + common)).sum =
      (ds.map cost).sum + ds.length * common := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]
    omega

/-- Pull out the common charge for every surviving order. -/
theorem literal_times_common (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (cost : Cut → ℕ) (common : ℕ)
    (clock : Clock I (fun d => cost d + common)) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map cost).sum + (Exec.candidates I).card * common ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I := by
  obtain ⟨time, delta⟩ := literal_times I pos lt clock
  have len := (automatic_spec I).2.2
  rw [ite_eq_left (And.intro pos lt)] at len
  rw [sum_cost, len, ← Nat.add_assoc] at time
  exact ⟨time, delta⟩

/-- An exact decomposition of both least TM2 budgets. Only the
prefix clocks still require running the large solver in each cut. -/
theorem record_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map (recordDuration I)).sum + (Exec.candidates I).card * suffixTicks I ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I :=
  literal_times_common I pos lt (recordDuration I) (suffixTicks I) (record_clock I)

end HasseCounting.Stack.SampleSweep.Segment
