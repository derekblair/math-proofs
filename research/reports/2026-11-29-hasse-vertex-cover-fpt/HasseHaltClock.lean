import HasseOutsideClock
import HasseEmptyClock

/-! Reattach the arithmetic prices to the independent controller sum.
Neither the time expression nor its arguments require a replay. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

def interpolationTicks (I : Input) (j : ℕ) :=
  if 0 < (Exec.core I).length then arithmeticAt I j + compactShared (Exec.core I).length I.n
  else emptyInterpolationTicks I

theorem interpolation_clock (I : Input) :
    Clock I (fun d => interpolationTicks I d.index) := by
  intro d valid
  dsimp only
  by_cases pos : 0 < (Exec.core I).length
  · rw [interpolationTicks, ite_eq_left pos]
    change Runs pairedInterpolation (before I d) (afterCall I d)
      (arithmeticOrder I d + compactShared (Exec.core I).length I.n)
    rw [compactShared_eq, ← perOrder_arithmetic I d valid pos]
    exact independent_clock I pos d valid
  rw [interpolationTicks, ite_eq_right pos]
  exact empty_clock I (by omega) d valid

def pairedTicks (I : Input) :=
  outsideTicks I + ((Loop.indices I).map (interpolationTicks I)).sum

theorem paired_exact (I : Input) :
    Trace pairedCode (some .header) (slots (encodeInput I) [] [] []) none
      (slots [] [] [] (encodeCount (count I))) (pairedTicks I) := by
  have calls : CallPrices I pairedInterpolation (interpolationTicks I) := by
    intro d valid
    exact ⟨ConvolutionReplay.sparseValue (Points.order I d.index),
      interpolation_clock I d valid⟩
  exact controller_exact (priced_orders calls (b := pairedConsumer.roundCost I)
    (pairedConsumer.round_runs I)) (pairedBody_runs I)

theorem paired_time (I : Input) :
    (pairedLiteral I).result.last = pairedTicks I :=
  congrArg Schedule.last (doubling_spec (paired_reaches I) (literal_cutoff (paired_exact I))).1

/-- This also checks the interpretation of the replay's final distance. -/
theorem outside_eq (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    outside (automatic I).result.last (automatic I).result.cuts = outsideTicks I := by
  have js := ((canonical_iff I _).mp (automatic_proper I pos lt).1).1.1
  have mapped := congrArg (List.map (interpolationTicks I)) js
  rw [List.map_map] at mapped
  have eq := (literal_times I pos lt (interpolation_clock I)).1
  rw [paired_time I, pairedTicks, ← mapped] at eq
  exact (Nat.add_right_cancel eq).symm

theorem paired_budget (I : Input) (fuel : ℕ) (word : List Bool) :
    Nonempty (Turing.TM2OutputsInTime pairedMachine.tm (encodeInput I) (some word) fuel) ↔
      pairedTicks I ≤ fuel ∧ word = encodeCount (count I) := by
  rw [← paired_time I]
  exact (pairedLiteral_spec I).2.2.2 fuel word

end HasseCounting.Stack.SampleSweep.Segment
