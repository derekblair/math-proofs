import HasseActionBalance
import HasseActionRun

/-! Count the net number of zeros and ones from all the action words.
A read followed by a replacement at the very same label cancels.
No cleanliness hypothesis on intermediate files is needed. -/
namespace HasseCounting.Stack.Replay.Actions

variable {K L : Type} [DecidableEq K] [Fintype K]

theorem net_log (b : Bool) {P : Program K L} {i j : Option L} {s t : Store K}
    {es : List (Edge K L)} (path : Linked P (cfg i s) es (cfg j t)) :
    stock b s + ((es.map (edgeStamp P)).map (net b)).sum = stock b t := by
  induction es generalizing i s with
  | nil =>
    change cfg i s = cfg j t at path
    have same : s = t := congrArg (fun c => c.stk) path
    rw [same,List.map_nil,List.map_nil,List.sum_nil,add_zero]
  | cons e es ih =>
    obtain ⟨src,step,more⟩ := path
    cases i with
    | none => cases step
    | some a =>
      change some (Turing.TM2.stepAux (compile (P a)) none s) = some e.2 at step
      rw [compile_exact] at step
      rw [← Option.some.inj step] at more
      have first : edgeStamp P e = stamp (P a) s := by rewrite [edgeStamp,src]; rfl
      rw [List.map_cons,List.map_cons,List.sum_cons,first,← add_assoc,net_step]
      exact ih more

end HasseCounting.Stack.Replay.Actions

namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Actions
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem word_balance (I : Input) (b : Bool) :
    ((allCodes I).map (net b)).sum =
      ((encodeCount (count I)).count b : ℤ) - ((encodeInput I).count b : ℤ) := by
  have path := net_log b (paired_log I).1
  have src := write_stock b (slots (K := Private) [] [] [] []) .source (encodeInput I)
  have dst := write_stock b (slots (K := Private) [] [] [] []) .output (encodeCount (count I))
  rw [set_source] at src
  rw [set_output] at dst
  rw [src,dst] at path
  change _ + (((encodeInput I).count b : ℤ) - 0) + ((allCodes I).map (net b)).sum =
    _ + (((encodeCount (count I)).count b : ℤ) - 0) at path
  omega

end HasseCounting.Stack.SampleSweep.Segment.Witness
