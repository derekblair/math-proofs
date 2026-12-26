import HasseStackReplay
import HasseDispatchTime
import HasseFullTime

/-! Relate the executable checks to both concrete machines. The
replay budget is a cutoff for the observer. It never enters a stack. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- At the original size convention, replay the unmodified grid program. -/
theorem pairedReplay (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    Replay.accepts (Replay.run pairedCode (pairedFactor k * 2 * ((encodeInput I).length+1)^4)
      (some .header) (Replay.initial Private (encodeInput I)))
      (encodeCount (HasseVertexCoverFPT.count I)) = true := by
  obtain ⟨m,tr,bounds⟩ := pairedTrace_bounds I
  exact (Replay.replay_iff _ _ _ _).mpr ⟨m,(bounds k hk).2.2,tr⟩

/-- The adaptive program accepts the same output, with every other
stack empty, for any fuel sufficient for its computed budget. -/
theorem adaptiveReplay (I : Input) {fuel : ℕ} (le : adaptiveBudget I ≤ fuel) :
    Replay.accepts (Replay.run adaptiveCode fuel (some .header)
      (Replay.initial Private (encodeInput I)))
      (encodeCount (HasseVertexCoverFPT.count I)) = true := by
  obtain ⟨m,tr,bound⟩ := adaptiveTrace I
  exact (Replay.replay_iff _ _ _ _).mpr ⟨m,bound.trans le,tr⟩

theorem adaptiveReplay_bits (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    Replay.accepts (Replay.run adaptiveCode (adaptiveFactor k * 2 * ((encodeInput I).length+1)^4)
      (some .header) (Replay.initial Private (encodeInput I)))
      (encodeCount (HasseVertexCoverFPT.count I)) = true :=
  adaptiveReplay I (adaptiveBudget_bits I hk).2

/-- A computable fuel and expected word even when the input is empty. -/
theorem adaptiveReplay_empty (I : Input) (hk : hasCoverAtMost I 0) :
    Replay.accepts (Replay.run adaptiveCode (emptyBudget I.n) (some .header)
      (Replay.initial Private (encodeInput I))) (encodeCount I.n.factorial) = true := by
  rw [← emptyCore_count I ((emptyCore_iff I).mpr hk)]
  exact adaptiveReplay I (emptyBudget_eq I hk).le

/-- Full cores have a computable cutoff and answer obtained without
evaluating any sample or even constructing the interpolation width. -/
theorem adaptiveReplay_full (I : Input) (h : (Exec.core I).length = I.n) :
    Replay.accepts (Replay.run adaptiveCode (fullBudget I.n) (some .header)
      (Replay.initial Private (encodeInput I))) (encodeCount (Exec.candidates I).card) = true := by
  rw [← fullCore_count I h]
  exact adaptiveReplay I (adaptiveBudget_full I h)

/-- The time reported by a successful full replay is sufficient for
the actual machine, with no correctness assumption on the input. -/
theorem adaptiveReplay_outputs (input output : List Bool) (fuel : ℕ)
    (ok : Replay.accepts (Replay.run adaptiveCode fuel (some .header)
      (Replay.initial Private input)) output = true) :
    Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm input (some output)
      (fuel - (Replay.run adaptiveCode fuel (some .header) (Replay.initial Private input)).1)) :=
  Replay.replay_outputs (controllerEntry adaptiveInterpolation) adaptiveBody.body input output fuel ok

end HasseCounting.Stack.SampleSweep
