import HasseStrictIndex
import HasseStreamGaps

/-! A complete comparison starting only with the input, search depths
and any list of proposed intervals. Obtain the stop by execution, save
one strict index and compare each step in the union and in every gap.
The index itself does not count as individual observation. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def strictPredict (I : Input) (a b : ℕ) : ℕ → ℕ :=
  let get := lookupPackets pairedCode pairedMatch (origin I) (strictRun I a b)
  fun i => ((get i).map Shot.code).getD 0

theorem strict_predict (I : Input) (a b i : ℕ) (lt : i < pairedTicks I) :
    (allCodes I)[i]? = some (strictPredict I a b i) := by
  obtain ⟨_,_,_,_,_,_,hit⟩ := strict_run I a b
  obtain ⟨x,found,_,word⟩ := hit i lt
  dsimp only [strictPredict]
  rewrite [found,word]; rfl

def observeRanges (I : Input) (a b : ℕ) (xs : Issued.Ranges) :=
  let s := solo I a
  let index := strictSlice pairedCode pairedMatch b s.acc.steps (origin I)
  let get := lookupPackets pairedCode pairedMatch (origin I) index
  let want := fun i => ((get i).map Shot.code).getD 0
  (s,Tandem.completeRanges I a b s.acc.steps want xs)

/-- Every well-formed interval schedule succeeds. A bad endpoint is
rejected even if all other intervals together cover the entire run. -/
theorem observe_ranges (I : Input) (a b n : ℕ) (xs : Issued.Ranges) :
    let r := observeRanges I a b xs
    r.1.pc = none ∧ memory r.1.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
    r.1.acc.steps = pairedTicks I ∧
    (r.2 = some n ↔ Issued.count (pairedTicks I) xs = some n) := by
  obtain ⟨halt,out,time,_⟩ := solo_halt I a
  refine ⟨halt,out,time,?_⟩
  change Tandem.completeRanges I a b (solo I a).acc.steps (strictPredict I a b) xs =
    some n ↔ _
  rw [time,Tandem.complete_ranges,and_iff_left (strict_predict I a b)]

/-- Equality with the stop detects exhaustive *initial* coverage.
The second pass is required for acceptance even for partial coverage. -/
theorem observed_full (I : Input) (a b n : ℕ) (xs : Issued.Ranges)
    (ok : (observeRanges I a b xs).2 = some n) :
    n = pairedTicks I ↔ ∀ i < pairedTicks I, Issued.Contains xs i :=
  Issued.count_full ((observe_ranges I a b n xs).2.2.2.mp ok)

end HasseCounting.Stack.SampleSweep.Segment.Witness
