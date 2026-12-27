import HasseRecordClock
import HasseResumeHalt

/-! Transfer the record boundary to the actual reconstruction label.
From that label a single arithmetic jump gives the same continuation
as paying the entire reconstruction duration on the controller. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {L : Type} {P : Program Bus (Label L)}

private theorem first_two {p q r : Flow Bus} (site : Site P (.seq p (.seq q r)))
    {s t : Store Bus} {a : ℕ} (front : Runs (.seq p q) s t a) :
    Trace P (some site.beginAt) s (some site.right.right.beginAt) t a := by
  cases front with
  | seq left right =>
    rw [Nat.add_comm]
    exact (left.trace site.left.placed).append (right.trace site.right.left.placed)

/-- Sparse representation just before the first reconstruction instruction. -/
def recordCells (I : Input) (d : Cut) :=
  (Replay.checkpoint recordFlow (callCells I d) (recordDuration I d)).2.2

theorem recordCells_eq (I : Input) (d : Cut) (valid : Valid I d) :
    Replay.store (recordCells I d) = (observeRecords I d valid).result.2 := by
  have placed : Placed (Replay.standalone recordFlow) recordFlow some none := fun _ => rfl
  have front := (observeRecords_spec I d valid).2.1
  obtain ⟨u, hu, eq⟩ := Replay.follow (front.trace placed) (callCells I d) (callCells_eq I d) 0
  rw [Nat.zero_add, Replay.run] at eq
  rw [recordCells, Replay.checkpoint, eq]
  exact hu

def recordsView (site : Site P pairedInterpolation) (I : Input) (d : Cut) (fuel : ℕ) :=
  Replay.view P fuel (some site.right.right.beginAt) (recordCells I d)

/-- Starting the observer at this point is exactly a local restart
of the unmodified interpolation, with no earlier call durations needed. -/
theorem resume_records (site : Site P pairedInterpolation) (I : Input)
    (i : ℕ) (d : Cut) (rest : List Cut) (atIndex : (automatic I).result.cuts.drop i = d :: rest)
    (valid : Valid I d) (fuel : ℕ) :
    resumeNth site I i (recordDuration I d) fuel = some (recordsView site I d fuel) := by
  have start : Trace P (some site.beginAt) (Replay.store (callCells I d))
      (some site.beginAt) (before I d) 0 := by rw [callCells_eq]; exact .refl
  have clock := record_clock I d valid
  have tr := first_two (p := Layout.gridOf layout) (q := mounted prepare pairedSample)
    (r := reconstruct) site (observeRecords_spec I d valid).2.1
  rw [← callCells_eq I d, ← recordCells_eq I d valid] at tr
  simp only [resumeNth, atIndex]
  rw [Replay.resume_eq site (callCells_eq I d) start clock,
    ite_eq_left (Nat.le_add_right (recordDuration I d) (suffixTicks I)), Nat.add_zero]
  exact congrArg some (Replay.view_append tr fuel)

/-- For all additional fuel, preserve control, every stack and surplus.
The accelerated side constructs only the returned word and continuation. -/
theorem records_jump (site : Site P pairedInterpolation) (I : Input) (d : Cut)
    (valid : Valid I d) (fuel : ℕ) :
    recordsView site I d (fuel + suffixTicks I) = exitView site I d fuel := by
  have tr := (observeRecords_spec I d valid).2.2.trace site.right.right.placed
  have cells : Replay.store (Replay.write (.work .out) (resultWord I d) (callCells I d)) =
      afterCall I d := by rw [Replay.store_write, callCells_eq, afterCall]
  rw [← recordCells_eq I d valid, ← cells] at tr
  exact Replay.view_append tr fuel

/-- At the last record boundary both controllers have the same sharp
threshold. The record builder's duration does not occur in the bound. -/
theorem final_records (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (i : ℕ) (d : Cut)
    (atIndex : (automatic I).result.cuts.drop i = [d]) (fuel spare : ℕ) (word : List Bool) :
    let t := suffixTicks I + (automatic I).result.last
    (recordsView pairedSite I d fuel = (spare, none, slots [] [] [] word) ↔
      t + spare = fuel ∧ word = encodeCount (count I)) ∧
    (recordsView adaptiveSite I d fuel = (spare, none, slots [] [] [] word) ↔
      t + spare = fuel ∧ word = encodeCount (count I)) := by
  have valid := (resume_both I pos lt i d [] atIndex 0 0).1
  have live : recordDuration I d ≤ literalCost I d := by
    rw [literalCost_split I d valid]
    exact Nat.le_add_right _ _
  have h := resume_halt I pos lt i d [] atIndex live fuel spare word
  rw [resume_records pairedSite I i d [] atIndex valid,
    resume_records adaptiveSite I i d [] atIndex valid] at h
  simpa [remaining, literalCost_split I d valid, outside] using h

end HasseCounting.Stack.SampleSweep.Segment
