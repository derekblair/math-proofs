import HasseGuidedViews
import HasseColumnTags
import HasseTagMatch

/-! Compare an entire proposed order of addressed instructions.
The packet stream and the rank requests never depend on a match.
A miss persists even if all later words have the expected tags. -/
namespace HasseCounting.Stack.Replay.Batch.TagPattern

abbrev Progress := Survey × Option Script

def check (s : Progress) (t : Tile) : Progress := (surveyStep s.1 t,visit s.2 t)

theorem check_fold (ts : List Tile) (s : Progress) :
    ts.foldl check s = (ts.foldl surveyStep s.1,ts.foldl visit s.2) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rewrite [List.foldl_cons,ih,List.foldl_cons,List.foldl_cons]; rfl

/-- The factor test starts each row. Include a failed read after
each scan, even the comparison that emits the quotient bit. -/
def columnLine (w z : ℕ) (div : Bool) : Line :=
  let pair := [(w,z),(1,0),(w,z+1),(1,0)]
  (1,0) :: (if div then pair ++ pair else pair)

def gap (n : ℕ) (p : Script) : Script :=
  if n = 0 then p else (1,[(n,0)]) :: p

theorem decode_gap (n : ℕ) (p : Script) :
    decode (gap n p) = List.replicate n 0 ++ decode p := by
  unfold gap
  split
  · rename_i h
    subst n
    rfl
  · rw [decode_cons,show (1 : ℕ) = 0+1 from rfl,copies_succ]
    simp only [letters,List.flatMap_cons,List.flatMap_nil,show copies 0 [(n,0)] = [] from rfl,
      List.append_nil]

end HasseCounting.Stack.Replay.Batch.TagPattern

namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def orderedSurvey (I : Input) (depth : ℕ) (f : PairedTag)
    (qs : List (ℕ × ℕ)) (p : TagPattern.Script) :=
  guidedViews I depth (fun s x => TagPattern.check s (x.recode pairedCode f))
    (surveyStart qs,some p)

theorem ordered_survey (I : Input) (depth : ℕ) (f : PairedTag)
    (qs : List (ℕ × ℕ)) (p : TagPattern.Script) :
    orderedSurvey I depth f qs p =
      (guidedPair I depth,(surveyTags I depth f qs).acc,
        (tagTiles I depth f).foldl TagPattern.visit (some p)) := by
  rw [orderedSurvey,guided_views]
  have result := (observe_tags I depth f TagPattern.check (surveyStart qs,some p)).2.2
  rw [TagPattern.check_fold] at result
  unfold observeTags at result
  rw [result,surveyTags,(observe_tags I depth f surveyStep (surveyStart qs)).2.2]

/-- Acceptance identifies every step, including every zero tag.
The expanded list occurs only in the specification. -/
theorem ordered_exact {I : Input} {depth : ℕ} {f : PairedTag}
    {qs : List (ℕ × ℕ)} {p : TagPattern.Script}
    (ok : (orderedSurvey I depth f qs p).2.2 = some []) :
    TagPattern.decode p = tagLog I f := by
  rw [ordered_survey] at ok
  have pass : (tagTiles I depth f).foldl TagPattern.visit (some p) = some [] := ok
  exact (TagPattern.exact_match pass).trans (tag_tiles I depth f).2

/-- The decoder cannot skip or insert positions. Every hit names
a compiled edge, even if a different search depth is used to read it. -/
theorem ordered_position {I : Input} {depth : ℕ} {f : PairedTag}
    {qs : List (ℕ × ℕ)} {p : TagPattern.Script}
    (ok : (orderedSurvey I depth f qs p).2.2 = some []) (other i z : ℕ) :
    (TagPattern.decode p)[i]? = some z ↔
      ∃ x, findShot pairedCode (pairedViews I other) i = some x ∧
        CompiledAt I i x ∧ f x.label x.result.2.2 = z := by
  rw [ordered_exact ok,← pick_once I depth f z i]
  constructor
  · intro ex
    obtain ⟨j,hit⟩ := ex.exists
    exact (pick_compiled I depth other f z j i z hit).2.2
  · rintro ⟨x,hit,step,same⟩
    apply (pick_once I depth f z i).mpr
    obtain ⟨l,w,rfl⟩ := findShot_exposed pairedCode hit
    rw [tagLog,List.getElem?_map,step.1,Option.map_some]
    have path := (expose_step pairedCode l w).2.1
    change f l (expose pairedCode l w).result.2.2 = z at same
    rw [← path] at same
    exact congrArg some same

end HasseCounting.Stack.SampleSweep.Segment.Witness
