import HasseWitnessLog
import HassePortObservation

/-! Recover each of the three separate prices from local observations.
A change to a phase boundary cannot be concealed by preserving the
total duration of the visit. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Projection
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def indicator (p : Phase) : Event → ℕ
  | .direct _ => 0
  | .inside q _ _ => if q = p then 1 else 0

private theorem count_span (I : Input) (d : Cut) (g p r : ℕ) (q : Phase) :
    (decode (spans I d g p r)).foldl (fun n e => n + indicator q e) 0 =
      match q with
      | .grid => g
      | .production => p
      | .reconstruction => r := by
  rw [total_spec (indicator q)]
  cases q <;> simp [spans, total, constantEvent, indicator]

theorem spans_injective (I : Input) (d : Cut) {g p r u v w : ℕ}
    (eq : decode (spans I d g p r) = decode (spans I d u v w)) :
    (g = u ∧ p = v) ∧ r = w := by
  have measure (q : Phase) := congrArg
    (fun es : List Event => es.foldl (fun n e => n + indicator q e) 0) eq
  have same (q : Phase) := (count_span I d g p r q).symm.trans
    ((measure q).trans (count_span I d u v w q))
  exact ⟨⟨same .grid, same .production⟩, same .reconstruction⟩

/-- Compare the proposed body with the run theorem by appending
the same suffix to halt. This comparison uses every internal step
and does not posit that either list has the required length. -/
theorem price_of_steps (I : Input) (d : Cut) (valid : Valid I d)
    {g p r : ℕ} {body tail : List PairedEdge} {t : Store Bus}
    (links : Replay.Linked pairedCode (cfg (some pairedSite.beginAt) (before I d)) body
      (cfg (some pairedSite.next) (afterCall I d)))
    (phase : body.map observeEdge = decode (spans I d g p r))
    (rest : Replay.Linked pairedCode (cfg (some pairedSite.next) (afterCall I d)) tail
      (cfg none t)) : price I d g p r = true := by
  obtain ⟨actual, run, mapped⟩ := call_blocks I d valid
  have same : body = actual :=
    List.append_cancel_right ((links.append rest).unique (run.append rest) rfl rfl).1
  rw [same, mapped] at phase
  simp only [price, Bool.and_eq_true, beq_iff_eq]
  exact spans_injective I d (u := (durations I d).grid) (v := (durations I d).production)
    (w := (durations I d).reconstruction) phase.symm

end HasseCounting.Stack.SampleSweep.Segment.Witness
