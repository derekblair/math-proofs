import HasseCallProjection

/-! Replay the caller, keeping its steps individually. At each checked
entry insert the three runs and resume at the compiler's continuation.
The length counts stored blocks, before any expansion. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Replay.Projection
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def projectFrom (I : Input) (last : ℕ) :
    List Cut → Option (Label pairedBody.Lbl) → Replay.Cells Bus → Blocks Event
  | [], pc, cells => singles pairedCode observeEdge last pc cells
  | d :: ds, pc, cells =>
    let r := Replay.run pairedCode d.steps pc cells
    let v := Replay.write (.work .out) (resultWord I d) r.2.2
    singles pairedCode observeEdge d.steps pc cells ++
      (callBlocks I d ++ projectFrom I last ds (some pairedSite.next) v)

theorem project_from (I : Input) (y : List Bool) (last : ℕ) (ds : List Cut)
    (pc : Option (Label pairedBody.Lbl)) (cells : Replay.Cells Bus)
    (ok : replay pairedSite I y 0 last ds pc cells = true) :
    Represents pairedCode observeEdge (cfg pc (Replay.store cells))
      (projectFrom I last ds pc cells) (cfg none (slots [] [] [] y)) ∧
    (projectFrom I last ds pc cells).length = outside last ds + 3 * ds.length := by
  induction ds generalizing pc cells with
  | nil =>
    simp only [replay, Bool.and_eq_true, beq_iff_eq, Replay.accepts_iff] at ok
    obtain ⟨used, stop, out⟩ := ok
    have tr := (Replay.run_trace pairedCode last pc cells).2
    rw [used, Nat.sub_zero, stop, out] at tr
    simpa only [projectFrom, outside, List.map_nil, List.sum_nil, List.length_nil,
      Nat.mul_zero, Nat.add_zero] using singles_spec tr observeEdge
  | cons d ds ih =>
    simp only [replay, Nat.add_zero, Bool.and_eq_true, atCall_iff] at ok
    obtain ⟨⟨⟨⟨used, enter⟩, valid⟩, start⟩, rest⟩ := ok
    have tr := (Replay.run_trace pairedCode d.steps pc cells).2
    rw [used, Nat.sub_zero, enter, start] at tr
    obtain ⟨first, size⟩ := singles_spec tr observeEdge
    obtain ⟨more, len⟩ := ih _ _ rest
    rw [Replay.store_write, start] at more
    change Represents pairedCode observeEdge (cfg (some pairedSite.next) (afterCall I d))
      _ _ at more
    refine ⟨first.append ((call_blocks I d valid).append more), ?_⟩
    have three : (callBlocks I d).length = 3 := rfl
    rw [projectFrom, List.length_append, List.length_append, size, three, len]
    simp only [outside, List.map_cons, List.sum_cons, List.length_cons]
    omega

def projectSchedule (I : Input) (w : Schedule) :=
  projectFrom I w.last w.cuts (some .header) (Replay.initial Private (encodeInput I))

theorem project_schedule (I : Input) (w : Schedule)
    (ok : check pairedSite I w.word 0 w.last w.cuts = true) :
    decode (projectSchedule I w) = (pairedLog I).map observeEdge ∧
      (projectSchedule I w).length = outside w.last w.cuts + 3 * w.cuts.length := by
  obtain ⟨⟨es, links, eq⟩, size⟩ := project_from I w.word w.last w.cuts (some .header)
    (Replay.initial Private (encodeInput I)) ok
  rw [Replay.initial_eq] at links
  rw [((paired_log_iff I es _).mp links).1] at eq
  exact ⟨eq.symm, size⟩

end HasseCounting.Stack.SampleSweep.Segment
