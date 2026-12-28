import HasseWitnessCheck

/-! A report about an execution implies local linkage through the
whole list. Count all hidden steps by reading phase multiplicities
from the reported list, independently of their arithmetic prices. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Projection
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {I : Input} {y : List Bool} {xs : List Item} {pc : PC} {s : Store Bus}
  {es : List PairedEdge}

theorem Describes.linked (h : Describes I y xs pc s es) :
    Replay.Linked pairedCode (cfg pc s) es (cfg none (slots [] [] [] y)) := by
  induction xs generalizing pc s es with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | cons x xs ih =>
    cases x with
    | one z =>
      cases pc with
      | none => exact False.elim h
      | some l =>
        obtain ⟨_, j, t, tail, rfl, step, rest⟩ := h
        exact ⟨rfl, step, ih rest⟩
    | visit i a g p r =>
      obtain ⟨_, body, tail, rfl, links, _, rest⟩ := h
      exact links.append (ih rest)

theorem Describes.length (h : Describes I y xs pc s es) : es.length = Witness.ticks xs := by
  induction xs generalizing pc s es with
  | nil =>
    rw [h.2.2]
    rfl
  | cons x xs ih =>
    rw [Witness.ticks, List.map_cons, List.sum_cons]
    cases x with
    | one z =>
      cases pc with
      | none => exact False.elim h
      | some l =>
        obtain ⟨_, j, t, tail, rfl, _, rest⟩ := h
        rw [List.length_cons, ih rest, cost]
        exact Nat.add_comm _ _
    | visit i a g p r =>
      obtain ⟨_, body, tail, rfl, _, phase, rest⟩ := h
      have len := congrArg List.length phase
      rw [List.length_map, decode_length] at len
      rw [List.length_append, len, ih rest, cost]
      simp only [spans, Replay.Projection.ticks, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc, Witness.ticks]

theorem issue_step (l : Label pairedBody.Lbl) (v : Replay.Cells Bus) :
    let u := Replay.issue (pairedCode l) v
    Turing.TM2.step (fun x => compile (pairedCode x)) (cfg (some l) (Replay.store v)) =
      some (cfg u.1 (Replay.store u.2)) := by
  change some (Turing.TM2.stepAux (compile (pairedCode l)) none (Replay.store v)) = _
  rw [compile_exact, Replay.issue_eq]

/-- The checker reconstructs states from the input. A visit starts
only after testing the exact store, including the natural subtotal. -/
theorem sound {v : Replay.Cells Bus} (ok : checkFrom I y xs pc v = true) :
    ∃ es, Describes I y xs pc (Replay.store v) es := by
  induction xs generalizing pc v with
  | nil =>
    rw [checkFrom, Replay.accepts_iff] at ok
    exact ⟨[], ok.1, ok.2, rfl⟩
  | cons x xs ih =>
    cases x with
    | one z =>
      cases pc with
      | none => exact (Bool.false_ne_true ok).elim
      | some l =>
        simp only [checkFrom, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨tail, rest⟩ := ih ok.2
        let u := Replay.issue (pairedCode l) v
        exact ⟨(cfg (some l) (Replay.store v), cfg u.1 (Replay.store u.2)) :: tail,
          ok.1, u.1, Replay.store u.2, tail, rfl, issue_step l v, rest⟩
    | visit i a g p r =>
      let d : Cut := ⟨0,i,a⟩
      simp only [checkFrom, Bool.and_eq_true, entry_iff, price, beq_iff_eq] at ok
      obtain ⟨⟨start, ⟨⟨hg, hp⟩, hr⟩⟩, more⟩ := ok
      obtain ⟨tail, rest⟩ := ih more
      rw [resume_eq I d v start.1.2] at rest
      obtain ⟨body, links, mapped⟩ := call_blocks I d start.1.1.2
      refine ⟨body ++ tail, start, body, tail, rfl, ?_, ?_, rest⟩
      · rw [start.1.1.1, start.1.2]
        exact links
      · rw [hg, hp, hr]
        exact mapped

end HasseCounting.Stack.SampleSweep.Segment.Witness
