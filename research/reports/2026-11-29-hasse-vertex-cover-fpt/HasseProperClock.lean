import HasseControllerComparison

/-! Exact comparison on the original programs, with no replay witness.
The test of the two sizes is paid once per compatible order. Reflect
the full runs, including halt, to both TM2 output predicates. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- The original program always interpolates, even at zero labels. -/
theorem paired_floor (I : Input) :
    ∃ t, (Exec.candidates I).card * callFloor I < t ∧
      Trace pairedCode (some .header) (slots (encodeInput I) [] [] []) none
        (slots [] [] [] (encodeCount (count I))) t := by
  have same : CallDelay I pairedInterpolation 0 := fun _ _ _ _ _ run => run
  obtain ⟨a, lo, left, _⟩ := compare_controller I same
  have tr := pairedBody.wrap_word (controllerEntry pairedInterpolation)
    (controllerEntry_eq pairedInterpolation) I left
    (Routines.value_enc_nat _ _ (Points.interpWidth_count I))
  exact ⟨_, by omega, tr⟩

/-- Both traces include the full grid, point solver and reconstruction
on every accepted tuple. The same duration occurs in each trace. -/
theorem proper_traces (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    ∃ t, (Exec.candidates I).card * callFloor I < t ∧
      Trace pairedCode (some .header) (slots (encodeInput I) [] [] []) none
        (slots [] [] [] (encodeCount (count I))) t ∧
      Trace adaptiveCode (some .header) (slots (encodeInput I) [] [] []) none
        (slots [] [] [] (encodeCount (count I)))
        (t + (Exec.candidates I).card * Segment.offset I) := by
  obtain ⟨a, lo, left, right⟩ := compare_controller I (proper_delay I pos lt)
  have value := Routines.value_enc_nat _ _ (Points.interpWidth_count I)
  have first := pairedBody.wrap_word (controllerEntry pairedInterpolation)
    (controllerEntry_eq pairedInterpolation) I left value
  have second := adaptiveBody.wrap_word (controllerEntry adaptiveInterpolation)
    (controllerEntry_eq adaptiveInterpolation) I right value
  rw [enc_length] at first second
  rw [show a + (Exec.candidates I).card * Segment.offset I + (I.n+1) +
      (Points.interpWidth I.n+1) =
      a + (I.n+1) + (Points.interpWidth I.n+1) + (Exec.candidates I).card * Segment.offset I
      by omega] at second
  exact ⟨_, by omega, first, second⟩

/-- First accepting budgets for all possible output words. In particular
the count of calls and the difference do not depend on a fuel supply,
a cover witness or the availability of a successful segment check. -/
theorem proper_machines (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    ∃ t, (Exec.candidates I).card * callFloor I < t ∧
      (∀ fuel word, Nonempty (Turing.TM2OutputsInTime pairedMachine.tm
        (encodeInput I) (some word) fuel) ↔ t ≤ fuel ∧ word = encodeCount (count I)) ∧
      (∀ fuel word, Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm
        (encodeInput I) (some word) fuel) ↔
          t + (Exec.candidates I).card * Segment.offset I ≤ fuel ∧ word = encodeCount (count I)) ∧
      ∀ k, hasCoverAtMost I k →
        t ≤ pairedFactor k * 2 * ((encodeInput I).length+1)^4 ∧
        t + (Exec.candidates I).card * Segment.offset I ≤
          adaptiveFactor k * 2 * ((encodeInput I).length+1)^4 := by
  obtain ⟨t, low, a, b⟩ := proper_traces I pos lt
  refine ⟨t, low, ?_, ?_, ?_⟩
  · intro fuel word
    exact (Replay.machine_iff (controllerEntry pairedInterpolation) pairedBody.body
      (encodeInput I) word fuel).trans (Replay.cutoff a fuel word)
  · intro fuel word
    exact (Replay.machine_iff (controllerEntry adaptiveInterpolation) adaptiveBody.body
      (encodeInput I) word fuel).trans (Replay.cutoff b fuel word)
  · intro k hk
    obtain ⟨_, pa, pbound⟩ := pairedTrace_bounds I
    obtain ⟨_, ad, abound⟩ := adaptiveTrace I
    exact ⟨(Replay.halt_unique a pa).1.le.trans (pbound k hk).2.2,
      (Replay.halt_unique b ad).1.le.trans (abound.trans (adaptiveBudget_bits I hk).2)⟩

/-- A pair of successful checks cannot omit or add a call on a proper
core. Comparing the two durations cancels even the unknown solver cost. -/
theorem Segment.calls_eq {I : Input} (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) {y : List Bool} {last : ℕ} {ds : List Segment.Cut}
    (ok : Segment.both I y last ds = true) :
    ds.length = (Exec.candidates I).card := by
  obtain ⟨_, _, p, q⟩ := proper_traces I pos lt
  obtain ⟨_, _, _, a, b⟩ := Segment.both_traces ok I.n (hasseCover_at_most_n I)
  have eq := (Replay.halt_unique b q).1
  rw [(Replay.halt_unique a p).1] at eq
  exact mul_right_cancel₀ (show Segment.offset I ≠ 0 by unfold Segment.offset; omega)
    (Nat.add_left_cancel eq)

end HasseCounting.Stack.SampleSweep
