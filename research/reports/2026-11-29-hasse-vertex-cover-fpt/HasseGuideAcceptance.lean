import HasseGuideEntry

/-! Strict acceptance at the actual checkpoint. The submitted
list of guides is unchanged, even when a search reaches the checkpoint
partway through a proposed jump. Lookup uses that very list. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open HasseVertexCoverFPT

theorem unchanged (I : Input) (h : (Exec.core I).length = 0) (a b : ℕ) :
    let s := (Tandem.reach I a b (widthBoundary I.n)).lead.state
    ∃ u, (submission 66283 I.n).foldl (acceptPacket pairedCode pairedMatch) (some s) = some u ∧
      u.pc = some builder.stop ∧ u.acc.steps = widthBoundary I.n + finishCost 66283 I.n := by
  let p := Tandem.reach I a b (widthBoundary I.n)
  obtain ⟨time,pc,entry⟩ := live_file I h a b
  obtain ⟨w,accept⟩ := builder_pass (by decide) entry
  obtain ⟨z,pass⟩ := accept p.lead.state.acc
  let u : Active := ⟨some builder.stop,w,z⟩
  have start : (⟨some builder.start,p.lead.state.stacks,p.lead.state.acc⟩ : Active) =
      p.lead.state := by
    rw [show some builder.start = p.lead.state.pc from pc.symm]
  change (submission 66283 I.n).foldl (acceptPacket pairedCode pairedMatch)
    (some ⟨some builder.start,p.lead.state.stacks,p.lead.state.acc⟩) = some u at pass
  rw [start] at pass
  obtain ⟨v,done,clock⟩ := receive_width p h time
  have same : u = v := Option.some.inj ((strict_retry pass).symm.trans done)
  refine ⟨u,pass,rfl,?_⟩
  rw [same,clock,show p.time = _ from time]

theorem unchanged_index (I : Input) (h : (Exec.core I).length = 0) (a b depth : ℕ) :
    let p := Tandem.reach I a b (widthBoundary I.n)
    let xs := submission 66283 I.n
    let get := lookupPackets pairedCode pairedMatch p.lead.state xs
    ∃ u q, xs.foldl (acceptPacket pairedCode pairedMatch) (some p.lead.state) = some u ∧
      (xs.map Prod.snd).foldl (Tandem.consume depth) (some p) = some q ∧
      u.acc.steps = widthBoundary I.n + finishCost 66283 I.n ∧ q.time = u.acc.steps ∧
      cfg q.lead.state.pc (memory q.lead.state.stacks 0) = cfg u.pc (memory u.stacks 0) ∧
      q.lead.state.acc.runs = u.acc.runs ∧
      (∀ j, get j = none ↔ finishCost 66283 I.n ≤ j) ∧
      ∀ j < finishCost 66283 I.n, ∃ x, get j = some x ∧
        CompiledAt I (widthBoundary I.n+j) x ∧ readWord xs j = some x.code := by
  let p := Tandem.reach I a b (widthBoundary I.n)
  have entry : p.lead.state.acc.steps = widthBoundary I.n := (live_file I h a b).1
  obtain ⟨u,pass,_,stop⟩ := unchanged I h a b
  obtain ⟨_,q,lit,sync,state,runs⟩ := p.receive_state (xs := submission 66283 I.n)
    (v := u) (strict_retry pass) depth
  refine ⟨u,q,pass,lit,stop,sync,state,runs,?_,?_⟩
  · intro j
    rw [packet_miss p.lead.valid pass j,submission_size]
  · intro j lt
    obtain ⟨x,found,ok,word⟩ := packet_lookup p.lead.valid pass j
      (by rw [submission_size]; exact lt)
    rw [entry] at ok
    exact ⟨x,found,ok,(readWord_eq _ _).trans word⟩

theorem unchanged_plan (a b : ℕ) :
    let s := (Tandem.reach (Points.antichain 0) a b (widthBoundary 0)).lead.state
    ∃ u, check s = some u ∧ u.pc = some builder.stop ∧ u.acc.steps = 10774805354764982 := by
  have h := (emptyCore_iff (Points.antichain 0)).mpr (Points.antichain_cover 0)
  obtain ⟨u,pass,pc,time⟩ := unchanged _ h a b
  change (submission 66283 0).foldl (acceptPacket pairedCode pairedMatch) _ = _ at pass
  rw [submission_zero] at pass
  exact ⟨u,pass,pc,time.trans (by decide +kernel : widthBoundary 0 + finishCost 66283 0 =
    10774805354764982)⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
