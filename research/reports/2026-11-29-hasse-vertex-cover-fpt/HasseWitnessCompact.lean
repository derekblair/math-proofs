import HasseWitnessBuild

/-! One item per caller instruction and one per interpolation,
with every action inside a caller instruction separately recoverable.
Even on the shortest input the literal expansion is enormous. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def compact (I : Input) : List Item :=
  match discover pairedSite I 0 (outsideTicks I) with
  | none => []
  | some w => record I w.last w.cuts (some .header) (Replay.initial Private (encodeInput I))

theorem compact_valid (I : Input) :
    validate I (encodeCount (count I)) (compact I) = true ∧
      (compact I).length = outsideTicks I + (Loop.indices I).length := by
  obtain ⟨w, idx, sums, ok, word, found⟩ := paired_schedule I
  have time := (check_trace pairedSite I _ 0 w.last w.cuts (interpolation_clock I) ok).halt_length
    (paired_exact I)
  have mapped := congrArg (List.map (interpolationTicks I)) idx
  simp only [List.map_map, Function.comp_def] at mapped
  rw [Nat.mul_zero, Nat.add_zero, pairedTicks, ← mapped] at time
  have outside_eq : outside w.last w.cuts = outsideTicks I := Nat.add_right_cancel time
  have size := congrArg List.length idx
  rw [List.length_map] at size
  rw [← idx] at sums
  rw [word] at ok
  obtain ⟨test, len⟩ := record_valid I (encodeCount (count I)) w.last w.cuts (some .header)
    (Replay.initial Private (encodeInput I)) sums ok
  rw [compact, found (outsideTicks I), ite_eq_left (le_refl (outsideTicks I))]
  rw [outside_eq, size] at len
  exact ⟨test, len⟩

theorem compact_zero :
    let I := Points.antichain 0
    (compact I).length = 158 ∧ validate I (encodeCount 1) (compact I) = true ∧
      ticks (compact I) = 54806021878359603266699481585837885 ∧
      Describes I (encodeCount 1) (compact I) (some .header)
        (slots (encodeInput I) [] [] []) (pairedLog I) := by
  let I := Points.antichain 0
  have h := (emptyCore_iff I).mpr (Points.antichain_cover 0)
  obtain ⟨ok, size⟩ := compact_valid I
  rw [zero_outside I h, zero_indices I h, show I.n = 0 from rfl] at size
  rw [emptyCore_count I h] at ok
  have time := (validate_exact ok).2.1.trans ((paired_minimum I).2.mpr rfl)
  exact ⟨size.trans (by decide), ok, time, (validate_iff _ _ _).mp ok⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
