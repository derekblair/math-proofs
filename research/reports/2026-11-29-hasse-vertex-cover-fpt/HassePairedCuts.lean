import HassePairedDirect

/-! Carry the log invariant through a sequence of stops, seeks, literal
windows and the final literal suffix. No saved stack image is an input. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

structure Checkpoint (I : Input) where
  state : Active
  valid : Aligned I state

namespace Checkpoint

variable {I : Input}

def first (I : Input) (stop : Stop) : Checkpoint I :=
  ⟨inspectFirst I stop,(aligned_start I).resume
    (walk_ok pairedCode pairedMatch 256 Tally.visit stop 2500000 (origin I))⟩

def seek (p : Checkpoint I) (depth gap : ℕ) : Checkpoint I :=
  ⟨travel pairedCode pairedMatch depth gap p.state,(p.valid.travel pairedMatch depth gap).1⟩

theorem seek_time (p : Checkpoint I) (depth gap : ℕ) :
    (p.seek depth gap).state.acc.steps = min (p.state.acc.steps+gap) (pairedTicks I) := by
  rw [← (paired_log I).2]
  exact (p.valid.travel pairedMatch depth gap).2

def collect (xs : List ℕ) (x : PairedShot) := x.code :: xs

private def consCode (xs : List ℕ) (e : PairedEdge) :=
  Replay.Actions.edgeStamp pairedCode e :: xs

private theorem agree (xs : List ℕ) (l : Label pairedBody.Lbl) (v : File Bus) :
    collect xs (expose pairedCode l v) = consCode xs (expose pairedCode l v).edge := by
  rw [collect,consCode,(expose_step pairedCode l v).2.2]

private theorem ordered (es : List PairedEdge) :
    (es.foldl consCode []).reverse = codes es := by
  have aux (ys : List PairedEdge) (xs : List ℕ) :
      ys.foldl consCode xs = (codes ys).reverse ++ xs := by
    induction ys generalizing xs with
    | nil => rfl
    | cons e ys ih =>
      rw [List.foldl_cons,ih]
      simp only [consCode,codes,List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append]
  rw [aux,List.append_nil,List.reverse_reverse]

def observe (p : Checkpoint I) (len : ℕ) : Checkpoint I × List ℕ :=
  let r := direct pairedCode collect len p.state []
  (⟨r.1,(p.valid.direct collect consCode agree len []).1⟩,r.2.reverse)

theorem observe_spec (p : Checkpoint I) (len : ℕ) :
    let r := p.observe len
    r.1.state.acc.steps = min (p.state.acc.steps+len) (pairedTicks I) ∧
      r.2 = ((allCodes I).drop p.state.acc.steps).take len := by
  obtain ⟨_,time,out⟩ := p.valid.direct collect consCode agree len []
  rw [(paired_log I).2] at time
  refine ⟨time,?_⟩
  change (direct pairedCode collect len p.state []).2.reverse = _
  rw [out,ordered]
  simp only [allCodes,codes,List.map_take,List.map_drop]

def ending (p : Checkpoint I) : Active × List ℕ :=
  let r := directRest I collect p.state p.valid []
  (r.1,r.2.reverse)

theorem ending_spec (p : Checkpoint I) :
    let r := p.ending
    r.1.pc = none ∧ memory r.1.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      r.1.acc.steps = pairedTicks I ∧
      (∀ z, r.1.acc.hits z = ((allCodes I).filter (· == z)).length) ∧
      r.2 = (allCodes I).drop p.state.acc.steps := by
  obtain ⟨halt,last,time,hits,out⟩ := direct_rest I p.state p.valid collect consCode agree []
  refine ⟨halt,last,time,hits,?_⟩
  change (directRest I collect p.state p.valid []).2.reverse = _
  rw [out,ordered]
  simp only [allCodes,codes,List.map_drop]

end Checkpoint
end HasseCounting.Stack.SampleSweep.Segment.Witness
