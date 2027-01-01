import HasseTagSurvey

/-! An addressed check for the two wide arithmetic units. A forward
column must save the operand it read. A rewind must copy both bits.
The action digits alone need not distinguish these directions. -/
namespace HasseCounting.Stack.Replay.Batch

/-- Tags k and k+1 are the forward and rewind directions. Reserve
5 for an invalid transfer on either of these two address sequences. -/
def columnTag {K : Type} [DecidableEq K] (rhs acc saved result : K) (k : ℕ) :
    Path K → ℕ
  | [(a,u),(b,v),(c,x),(d,y)] =>
    let forward := a == rhs && b == acc && c == saved && d == result
    let back := a == saved && b == result && c == rhs && d == acc
    if forward || back then
      if (u == 1 || u == 2) && (v == 1 || v == 2) && x.val == u.val+2 &&
          (y == 3 || y == 4) && (!back || y.val == v.val+2) then
        if forward then k else k+1
      else 5
    else 0
  | _ => 0

end HasseCounting.Stack.Replay.Batch

namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def transferTag : PairedTag := fun _ ds =>
  let sample := columnTag (slot .b) (slot .c) (slot .e) (slot .f) 1 ds
  if sample == 0 then columnTag (lag .rhs) (lag .aout) (lag .saved) (lag .result) 3 ds
  else sample

/-- The count tests an arbitrary property of the addressed path on
every compiled edge. It is independent of the rank requests. -/
theorem survey_absent (I : Input) (depth : ℕ) (f : PairedTag) (qs : List (ℕ × ℕ)) (z : ℕ) :
    (surveyTags I depth f qs).acc.1.hits z = 0 ↔
      ∀ e ∈ pairedLog I, edgeTag pairedCode f e ≠ z := by
  rw [(survey_tags I depth f qs).2.2.1,← pick_absent I depth f z,pick_miss I depth depth]
  omega

theorem empty_transfer_survey (depth : ℕ) (qs : List (ℕ × ℕ)) :
    let I := Points.antichain 0
    let r := surveyTags I depth transferTag qs
    r.pc = none ∧ memory r.stacks 0 = slots [] [] [] (encodeCount 1) ∧
      r.acc.1.steps = 54806021878359603266699481585837885 ∧
      (r.acc.1.hits 5 = 0 ↔ ∀ e ∈ pairedLog I, edgeTag pairedCode transferTag e ≠ 5) := by
  let I := Points.antichain 0
  obtain ⟨halt,out,acc,_⟩ := survey_tags I depth transferTag qs
  have time : pairedTicks I = pairedMinimum := (paired_minimum I).2.mpr rfl
  have empty := (emptyCore_iff I).mpr (Points.antichain_cover 0)
  rw [emptyCore_count I empty] at out
  refine ⟨halt,out,?_,survey_absent I depth transferTag qs 5⟩
  rewrite [acc,(tag_count I depth transferTag).2.2.1,time]; rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness
