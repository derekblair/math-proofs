import HasseWitnessPhases

/-! Equivalence to the chronological list delivered by the original
paired controller. The reverse direction uses a literal list of TM2
steps as evidence, without any assumption on arithmetic clocks. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {I : Input} {y : List Bool} {xs : List Item} {pc : PC} {es : List PairedEdge}

theorem complete {v : Replay.Cells Bus} (h : Describes I y xs pc (Replay.store v) es) :
    checkFrom I y xs pc v = true := by
  induction xs generalizing pc v es with
  | nil =>
    rw [checkFrom, Replay.accepts_iff]
    exact ⟨h.1, h.2.1⟩
  | cons x xs ih =>
    cases x with
    | one z =>
      cases pc with
      | none => exact False.elim h
      | some l =>
        obtain ⟨sig, j, t, tail, _, step, rest⟩ := h
        have same := Option.some.inj (step.symm.trans (issue_step l v))
        have addr := congrArg (fun c => c.l) same
        have mem := congrArg (fun c => c.stk) same
        change j = (Replay.issue (pairedCode l) v).1 at addr
        change t = Replay.store (Replay.issue (pairedCode l) v).2 at mem
        rw [addr, mem] at rest
        simp only [checkFrom, Bool.and_eq_true, beq_iff_eq]
        exact ⟨sig, ih rest⟩
    | visit i a g p r =>
      let d : Cut := ⟨0,i,a⟩
      obtain ⟨start, body, tail, _, links, phase, rest⟩ := h
      rw [start.1.1.1, start.1.2] at links
      have priced := price_of_steps I d start.1.1.2 links phase rest.linked
      rw [← resume_eq I d v start.1.2] at rest
      simp only [checkFrom, Bool.and_eq_true, entry_iff]
      exact ⟨⟨start, priced⟩, ih rest⟩

theorem validate_iff (I : Input) (y : List Bool) (xs : List Item) :
    validate I y xs = true ↔
      Describes I y xs (some .header) (slots (encodeInput I) [] [] []) (pairedLog I) := by
  unfold validate
  constructor
  · intro ok
    obtain ⟨es, report⟩ := sound ok
    rw [Replay.initial_eq] at report
    have same := ((paired_log_iff I es _).mp report.linked).1
    rwa [← same]
  · intro h
    rw [← Replay.initial_eq (K := Private)] at h
    exact complete h

/-- The successful list fixes the entire execution, even for a
mixture of literal and compressed visits. -/
theorem validate_exact (ok : validate I y xs = true) :
    y = encodeCount (count I) ∧ ticks xs = pairedTicks I ∧
      ∀ log, Describes I y xs (some .header) (slots (encodeInput I) [] [] []) log ↔
        log = pairedLog I := by
  have report := (validate_iff I y xs).mp ok
  have last := ((paired_log_iff I _ _).mp report.linked).2
  refine ⟨congrFun last .output, report.length.symm.trans (paired_log I).2, ?_⟩
  intro log
  exact ⟨fun h => ((paired_log_iff I _ _).mp h.linked).1, fun eq => eq.symm ▸ report⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
