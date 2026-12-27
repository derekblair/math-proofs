import HasseReplayTimes

/-! An executable clock for each missing duration. From the input,
tuple index and accumulator alone, run the production interpolation
as a standalone flow and read the duration and complete return store.
This is deliberately expensive. Ordinary schedule search never calls it. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- Serialize exactly the stacks supplied by the compiled controller.
The proposed distance plays no part in this initialization. -/
def callCells (I : Input) (d : Cut) : Replay.Cells Bus :=
  let w := Points.interpWidth I.n
  let h := (Exec.core I).length
  let v : Replay.Cells Bus := [(.work .acc, enc w d.acc)]
  let v := Replay.write (loop .core) (ulist (Odometer.ids (Exec.core I))) v
  let v := Replay.write (loop .word) (ulist (Loop.tuple I d.index)) v
  let v := Replay.write (loop .bound) (unary (h-1)) v
  let v := Replay.write (loop .size) (unary h) v
  let v := Replay.write (loop .width) (unary I.n) v
  let v := Replay.write (loop .table) (comparisonBits I) v
  let v := Replay.write (.work .wd) (unary w) v
  Replay.write (loop .census) (ulist (Loop.roundCensus I d.index)) v

theorem callCells_eq (I : Input) (d : Cut) :
    Replay.store (callCells I d) = before I d := by
  have initial : Replay.store (K := Bus) [(.work .acc, enc (Points.interpWidth I.n) d.acc)] =
      parked I d := by
    funext x
    cases x with
    | work v => cases v <;> rfl
    | _ => rfl
  simp only [callCells, Replay.store_write, initial, before, Cons.staged, Cons.base]

theorem call_reaches (I : Input) (d : Cut) (valid : Valid I d) :
    Reaches (Replay.flowTrial pairedInterpolation (callCells I d)) := by
  obtain ⟨_, hc, _, _⟩ := clock_exists I I.n (hasseCover_at_most_n I)
  exact reaches_of_cutoff (Replay.flowTrial_cutoff (hc d valid) (callCells_eq I d))

/-- No sample or width substitutions. Return the exit store obtained
from the code, without evaluating the unperturbed convolution. -/
def literalCall (I : Input) (d : Cut) (valid : Valid I d) : Observation (ℕ × Store Bus) :=
  doubling (Replay.flowTrial pairedInterpolation (callCells I d)) (call_reaches I d valid)

theorem literalCall_spec {I : Input} {d : Cut} (valid : Valid I d) {cost : Cut → ℕ}
    (hc : Clock I cost) :
    (literalCall I d valid).result = (cost d, afterCall I d) ∧
      FirstBudget (literalCall I d valid) (cost d) :=
  doubling_spec (call_reaches I d valid)
    (Replay.flowTrial_cutoff (hc d valid) (callCells_eq I d))

/-- Extend the measurement by zero on indices that cannot be called. -/
def literalCost (I : Input) (d : Cut) : ℕ :=
  if h : Valid I d then (literalCall I d h).result.1 else 0

theorem literalCost_eq {I : Input} {cost : Cut → ℕ} (hc : Clock I cost)
    {d : Cut} (valid : Valid I d) : literalCost I d = cost d := by
  rw [literalCost, dite_eq_left valid, (literalCall_spec valid hc).1]

theorem literalCost_clock (I : Input) : Clock I (literalCost I) := by
  obtain ⟨_, hc, _, _⟩ := clock_exists I I.n (hasseCover_at_most_n I)
  intro d valid
  rw [literalCost_eq hc valid]
  exact hc d valid

/-- All three clocks are now functions of the input. No auxiliary
cost, cut list, fuel, cover bound or expected answer is supplied. -/
theorem literal_decomposition (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    (pairedLiteral I).result.last =
      outside (automatic I).result.last (automatic I).result.cuts +
        ((automatic I).result.cuts.map (literalCost I)).sum ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I :=
  literal_times I pos lt (literalCost_clock I)

end HasseCounting.Stack.SampleSweep.Segment
