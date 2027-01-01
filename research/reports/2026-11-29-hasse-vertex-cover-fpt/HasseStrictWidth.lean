import HasseStrictIndex

/-! Strictly index the width words for every empty greedy core.
The regenerated packets depend on the entry file. Neither the number
of packets nor their guides are asserted to equal the submission's. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem strict_width (I : Input) (h : (Exec.core I).length = 0) (a b depth : ℕ) :
    let p := Tandem.reach I a b (widthBoundary I.n)
    let xs := submission 66283 I.n
    let ys := p.repack depth xs
    let get := lookupPackets pairedCode pairedMatch p.lead.state ys
    ∃ u, ys.foldl (acceptPacket pairedCode pairedMatch) (some p.lead.state) = some u ∧
      u.acc.steps = widthBoundary I.n + finishCost 66283 I.n ∧
      ys.flatMap Packet.words = widthWords 66283 I.n ∧
      (∀ j, get j = none ↔ finishCost 66283 I.n ≤ j) ∧
      ∀ j < finishCost 66283 I.n, ∃ x, get j = some x ∧
        CompiledAt I (widthBoundary I.n+j) x ∧ readWord xs j = some x.code := by
  let p := Tandem.reach I a b (widthBoundary I.n)
  obtain ⟨v,_,pass,_,time,_⟩ := checked_width I h a b depth
  obtain ⟨u,ok,same,last,_,_,miss,hit⟩ := p.strict_index depth pass
  have first := Tandem.predict_width I h 0 (by
    unfold finishCost
    exact Nat.add_pos_right _ (Nat.zero_lt_succ 66283))
  have bound := (List.getElem?_eq_some_iff.mp first).1
  rw [(capture_all I).2] at bound
  have start : p.time = widthBoundary I.n := by
    unfold p
    rw [Tandem.reach_time,min_eq_left (by omega)]
  rw [Tandem.durationOf_eq,submission_size] at miss hit
  rw [start] at hit
  exact ⟨u,ok,last.trans time,same.trans (submission_words 66283 _ (by decide)),miss,hit⟩

/-- The same strict producer can be used from the middle of a row.
The packet reader and the literal checker agree at the requested cut. -/
theorem strict_cut (I : Input) (h : (Exec.core I).length = 0) (a b depth offset n : ℕ)
    (fits : offset+n ≤ finishCost 66283 I.n) :
    let entry := widthBoundary I.n + offset
    let p := Tandem.reach I a b entry
    let xs := strictSlice pairedCode pairedMatch depth n p.lead.state
    let r := Tandem.checkWidth I a b offset n
    ∃ u, xs.foldl (acceptPacket pairedCode pairedMatch) (some p.lead.state) = some u ∧
      u.acc.steps = entry+n ∧ r.2 = (entry+n,true) ∧
      cfg u.pc (memory u.stacks 0) =
        cfg r.1.lead.state.pc (memory r.1.lead.state.stacks 0) ∧
      ∀ j < n, readWord xs j = readWord (submission 66283 I.n) (offset+j) := by
  let entry := widthBoundary I.n + offset
  let p := Tandem.reach I a b entry
  let r := Tandem.checkWidth I a b offset n
  obtain ⟨endTime,checked⟩ := Tandem.check_width I h a b offset n fits
  have live : entry+n ≤ pairedTicks I :=
    (show r.1.time = entry+n from endTime) ▸
      (show r.1.time ≤ pairedTicks I from r.1.lead.valid.le.trans_eq (paired_log I).2)
  have start : p.lead.state.acc.steps = entry :=
    (Tandem.reach_time I a b entry).trans (min_eq_left (by omega))
  obtain ⟨u,ok,valid,time,words⟩ := p.lead.valid.strictSlice pairedMatch depth n
  rw [start,(paired_log I).2,min_eq_left live] at time
  refine ⟨u,ok,time,checked,Recorder.same_config valid r.1.lead.valid
    (time.trans endTime.symm),?_⟩
  intro j lt
  rw [unread,List.map_drop,start] at words
  rw [readWord_eq,words,List.getElem?_take_of_lt lt,List.getElem?_drop,readWord_eq,
    submission_words 66283 _ (by decide)]
  have inside : offset+j < finishCost 66283 I.n := by omega
  unfold entry
  rw [Nat.add_assoc]
  exact (Tandem.predict_width I h _ inside).trans (Tandem.predict_list I _ inside).symm

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
