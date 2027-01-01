import HasseWindowIndex
import HasseSoloRun
import HasseWidthAcceptance

/-! Two instances of the packet index. A complete submission may
use any grouping or hints. For the width interval the submission
is fixed before either cursor leaves the input header. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- An index through the first halt exists precisely for the original
action sequence. In particular, the same lookup function provides all
compiled steps. It can be queried in any order, including after halt. -/
theorem indexed_halt_iff (I : Input) (xs : List Packet) (depth other : ℕ) :
    (∃ u get, (Tandem.start I).indexWindow xs depth = some (u,get) ∧
      u.pc = none ∧ memory u.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      u.acc.steps = pairedTicks I ∧ u.acc.runs = (solo I other).acc.runs ∧
      (∀ z, u.acc.hits z = (solo I other).acc.hits z) ∧
      (∀ j, get j = none ↔ pairedTicks I ≤ j) ∧
      ∀ j < pairedTicks I, ∃ x, get j = some x ∧ CompiledAt I j x ∧
        (xs.flatMap Packet.words)[j]? = some x.code) ↔
      xs.flatMap Packet.words = (walkPaired I capture []).1.2.reverse := by
  let p := Tandem.start I
  have whole : (∃ v, p.receive xs = some v ∧ v.pc = none) ↔
      xs.flatMap Packet.words = (walkPaired I capture []).1.2.reverse := by
    rw [p.receive_exact xs depth,p.consume_exact,List.flatMap_map,
      show p.time = 0 from rfl,List.drop_zero,(capture_all I).1]
    exact eq_comm
  constructor
  · rintro ⟨v,get,pass,halt,_⟩
    apply whole.mp
    refine ⟨v,?_,halt⟩
    rw [← p.indexWindow_state xs depth]
    exact congrArg (Option.map Prod.fst) pass
  · intro words
    obtain ⟨v,pass,halt⟩ := whole.mpr words
    obtain ⟨get,index,miss,hit⟩ := p.indexWindow_ok depth pass
    have valid : Aligned I v :=
      (p.lead.valid.retry_sound (xs := xs) (eq := pairedMatch) pass).1
    obtain ⟨out,time,hits⟩ := valid.counts.done halt
    have len : (xs.flatMap Packet.words).length = pairedTicks I := by
      rw [words,(capture_all I).1,(capture_all I).2]
    rw [len] at miss hit
    rw [show p.time = 0 from rfl] at hit
    obtain ⟨_,_,_,runs,bins,_⟩ := solo_halt I other
    refine ⟨v,get,index,halt,out,time.trans (capture_all I).2,
      (runs_halt valid halt).trans runs.symm,fun z => (hits z).trans (bins z).symm,miss,?_⟩
    intro j lt
    simpa only [Nat.zero_add] using hit j lt

namespace WidthPackets

/-- Starting from the encoded input, recover both configurations
and the independent packet word at every offset of the width stage. -/
theorem indexed_width (I : Input) (h : (Exec.core I).length = 0) (a b depth : ℕ) :
    let p := Tandem.reach I a b (widthBoundary I.n)
    let xs := submission 66283 I.n
    ∃ v get, p.indexWindow xs depth = some (v,get) ∧
      v.acc.steps = widthBoundary I.n + finishCost 66283 I.n ∧
      (∀ j, get j = none ↔ finishCost 66283 I.n ≤ j) ∧
      ∀ j < finishCost 66283 I.n, ∃ x, get j = some x ∧
        CompiledAt I (widthBoundary I.n+j) x ∧ readWord xs j = some x.code := by
  let p := Tandem.reach I a b (widthBoundary I.n)
  obtain ⟨v,_,pass,_,stop,_⟩ := checked_width I h a b depth
  obtain ⟨get,index,miss,hit⟩ := p.indexWindow_ok depth pass
  have first := Tandem.predict_width I h 0 (by
    unfold finishCost
    exact Nat.add_pos_right _ (Nat.zero_lt_succ 66283))
  have bound := (List.getElem?_eq_some_iff.mp first).1
  rw [(capture_all I).2] at bound
  have start : p.time = widthBoundary I.n := by
    unfold p
    rw [Tandem.reach_time,min_eq_left (by omega)]
  rw [submission_size] at miss hit
  rw [start] at hit
  refine ⟨v,get,index,stop,miss,?_⟩
  intro j lt
  obtain ⟨x,found,step,word⟩ := hit j lt
  exact ⟨x,found,step,(readWord_eq _ _).trans word⟩

end WidthPackets
end HasseCounting.Stack.SampleSweep.Segment.Witness
