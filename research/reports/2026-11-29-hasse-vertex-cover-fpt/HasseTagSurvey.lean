import HassePairedSelect

/-! Count all tags and locate any finite list of occurrences during
the same execution. Requests can be out of order, repeated or absent. -/
namespace HasseCounting.Stack.Replay.Batch

abbrev Survey := Tally × List (ℕ × Picker)

def surveyStart (qs : List (ℕ × ℕ)) : Survey :=
  (Tally.start,qs.map fun q => (q.1,Picker.waiting 0 q.2))

def surveyStep (s : Survey) (t : Tile) : Survey :=
  (s.1.visit t,s.2.map fun q => (q.1,Picker.visit q.1 q.2 t))

theorem survey_fold (ts : List Tile) (s : Survey) :
    ts.foldl surveyStep s =
      (ts.foldl Tally.visit s.1,s.2.map fun q => (q.1,ts.foldl (Picker.visit q.1) q.2)) := by
  induction ts generalizing s with
  | nil =>
    change s = (s.1,s.2.map id)
    simp
  | cons t ts ih =>
    rw [List.foldl_cons,ih]
    simp only [surveyStep,List.foldl_cons,List.map_map,Function.comp_def]

end HasseCounting.Stack.Replay.Batch

namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def surveyTags (I : Input) (depth : ℕ) (f : PairedTag) (qs : List (ℕ × ℕ)) :=
  observeTags I depth f surveyStep (surveyStart qs)

theorem survey_tags (I : Input) (depth : ℕ) (f : PairedTag) (qs : List (ℕ × ℕ)) :
    let r := surveyTags I depth f qs
    r.pc = none ∧ memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      r.acc.1 = (tagCount I depth f).acc ∧
      r.acc.2.map (fun q => q.2.result) = qs.map (fun q => pickTag I depth f q.1 q.2) := by
  obtain ⟨halt,out,acc⟩ := observe_tags I depth f surveyStep (surveyStart qs)
  refine ⟨halt,out,?_,?_⟩
  · rw [surveyTags,acc,survey_fold,tagCount,(observe_tags I depth f Tally.visit Tally.start).2.2] <;> rfl
  · rw [surveyTags,acc,survey_fold]
    simp only [surveyStart,List.map_map,Function.comp_def]
    refine List.map_congr_left fun q _ => ?_
    rw [Picker.fold_eq,(tag_tiles I depth f).2,pick_tag]

end HasseCounting.Stack.SampleSweep.Segment.Witness
