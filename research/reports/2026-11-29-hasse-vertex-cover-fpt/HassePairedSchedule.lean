import HasseHaltClock

/-! The paired program always enters interpolation on successful
tuples. Its own schedule exists even when the adaptive program takes
a shortcut and has no interpolation visits at all. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

private def pairedHistory (I : Input) : History pairedCode pairedCode where
  holds a _ s seen := ∃ (last : ℕ) (ds : List Cut),
    seen ++ ds.map Cut.index = Loop.indices I ∧
    ds.map Cut.acc = (ds.map Cut.index).map (Loop.subtotal I) ∧
    Continues pairedSite I (encodeCount (count I)) 0 last ds a s
  back := by
    intro i j k l s t n xs left _ tail
    obtain ⟨last, ds, order, sums, run⟩ := tail
    refine ⟨addLast n last ds, addSteps n ds, ?_, ?_, run.prepend left⟩
    · cases ds <;> exact order
    · cases ds <;> exact sums

private theorem paired_calls (I : Input) :
    CallHistory pairedInterpolation (pairedHistory I) I := by
  intro d good zero sum
  refine ⟨⟨_, interpolation_clock I d good⟩, ?_⟩
  intro xs tail
  obtain ⟨last, ds, order, sums, run⟩ := tail
  refine ⟨last, d :: ds, ?_, ?_, ?_⟩
  · rw [List.append_assoc] at order
    exact order
  · simp only [List.map_cons, sum, sums]
  · exact Continues.cut (site := pairedSite) d good (by rw [zero]; exact .refl) run

/-- For every input, searching the paired controller alone requires
exactly its ordinary time. All tuple indices and subtotals are forced. -/
theorem paired_schedule (I : Input) :
    ∃ w : Schedule, w.cuts.map Cut.index = Loop.indices I ∧
      w.cuts.map Cut.acc = (Loop.indices I).map (Loop.subtotal I) ∧
      check pairedSite I w.word 0 w.last w.cuts = true ∧
      w.word = encodeCount (count I) ∧
      ∀ fuel, discover pairedSite I 0 fuel =
        if outsideTicks I ≤ fuel then some w else none := by
  have terminal : (pairedHistory I).holds none none
      (slots [] [] [] (encodeCount (count I))) (Loop.indices I) := by
    refine ⟨0, [], List.append_nil _, rfl, ?_⟩
    intro cells h
    simp [replay, Replay.run, Replay.accepts_iff, h]
  obtain ⟨last, ds, idx, sums, run⟩ :=
    track_frame pairedInterpolation (pairedHistory I) (paired_calls I) terminal
  rw [List.nil_append] at idx
  rw [idx] at sums
  have ok : check pairedSite I (encodeCount (count I)) 0 last ds = true :=
    run (Replay.initial Private (encodeInput I)) (Replay.initial_eq _)
  have time := (check_trace pairedSite I _ 0 last ds (interpolation_clock I) ok).halt_length
    (paired_exact I)
  have mapped := congrArg (List.map (interpolationTicks I)) idx
  rw [List.map_map] at mapped
  rw [Nat.mul_zero, Nat.add_zero, pairedTicks, ← mapped] at time
  have price : outside last ds = outsideTicks I := Nat.add_right_cancel time
  let w : Schedule := ⟨encodeCount (count I), last, ds⟩
  refine ⟨w, idx, sums, ok, rfl, ?_⟩
  intro fuel
  have found := discover_cutoff (w := w) idx sums ok fuel
  rw [Nat.mul_zero, Nat.add_zero] at found
  rw [← price]
  exact found

end HasseCounting.Stack.SampleSweep.Segment
