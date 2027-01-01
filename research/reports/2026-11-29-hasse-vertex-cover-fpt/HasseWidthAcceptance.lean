import HasseWidthSubmission
import HasseWidthPacketCheck

/-! Discharge the width window test with the independently constructed
packets. No witness of a successful packet check or supplied end time
is needed. The fast path of the strict reader is a separate test. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Read one word by subtracting whole packet areas and bisecting
within the selected packet. A request at the endpoint fails. -/
def readWord : List Packet → ℕ → Option ℕ
  | [], _ => none
  | x :: xs, j =>
    if j < x.2.ticks then x.2.wordAt j else readWord xs (j-x.2.ticks)

theorem readWord_eq (xs : List Packet) (j : ℕ) :
    readWord xs j = (xs.flatMap Packet.words)[j]? := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [readWord,List.flatMap_cons,Packet.words]
    by_cases hit : j < x.2.ticks
    · have fits : j < x.2.expand.length := by rw [Tile.length]; exact hit
      rw [ite_eq_left hit,Tile.wordAt_eq,List.getElem?_append_left fits]
    · have past : x.2.expand.length ≤ j := by rw [Tile.length]; exact not_lt.mp hit
      rw [ite_eq_right hit,ih,List.getElem?_append_right past,Tile.length]

theorem submission_size (n : ℕ) :
    ((submission 66283 n).flatMap Packet.words).length = finishCost 66283 n := by
  rw [submission_words 66283 _ (by decide)]
  exact (width_words 66283 n (fun _ => [])).1

variable {I : Input}

/-- All valid offsets refer to the compiled step. The index uses
only n. It need not compute the cover, grid, scale or live state. -/
theorem read_compiled (I : Input) (h : (Exec.core I).length = 0) (depth j : ℕ)
    (lt : j < finishCost 66283 I.n) :
    ∃ x, inspectAt I depth (widthBoundary I.n+j) = some x ∧
      CompiledAt I (widthBoundary I.n+j) x ∧
      readWord (submission 66283 I.n) j = some x.code := by
  have step := Tandem.predict_width I h j lt
  have bound := (List.getElem?_eq_some_iff.mp step).1
  rw [(capture_all I).2] at bound
  obtain ⟨x,hit,ok,word⟩ := inspect_compiled I depth _ bound
  refine ⟨x,hit,ok,?_⟩
  rw [readWord_eq,submission_words 66283 _ (by decide),Tandem.predict_list I j lt,← step,word]

theorem receive_width (p : Tandem I) (h : (Exec.core I).length = 0)
    (start : p.time = widthBoundary I.n) :
    ∃ v, p.receive (submission 66283 I.n) = some v ∧ v.acc.steps = p.time + finishCost 66283 I.n := by
  have fits : 0 + ((submission 66283 I.n).flatMap Packet.words).length ≤ finishCost 66283 I.n := by
    rewrite [Nat.zero_add,submission_size]; exact le_rfl
  have pass := window p (submission 66283 I.n) h 0 (by rw [Nat.add_zero]; exact start) fits
  dsimp only at pass
  rw [submission_size] at pass
  apply pass.mpr
  intro j lt
  rw [submission_words 66283 _ (by decide),start]
  exact Tandem.predict_list I j lt

/-- The entry is obtained by two searches from the header. The third
depth belongs to the individual checker of the submitted tiles. -/
theorem checked_width (I : Input) (h : (Exec.core I).length = 0) (a b depth : ℕ) :
    let p := Tandem.reach I a b (widthBoundary I.n)
    let xs := submission 66283 I.n
    ∃ v q, p.receive xs = some v ∧
      (xs.map Prod.snd).foldl (Tandem.consume depth) (some p) = some q ∧
      v.acc.steps = widthBoundary I.n + finishCost 66283 I.n ∧ q.time = v.acc.steps ∧
      cfg q.lead.state.pc (memory q.lead.state.stacks 0) = cfg v.pc (memory v.stacks 0) ∧
      q.lead.state.acc.runs = v.acc.runs := by
  let p := Tandem.reach I a b (widthBoundary I.n)
  have first := Tandem.predict_width I h 0 (by
    unfold finishCost
    exact Nat.add_pos_right _ (Nat.zero_lt_succ 66283))
  have bound := (List.getElem?_eq_some_iff.mp first).1
  rw [(capture_all I).2] at bound
  have start : p.time = widthBoundary I.n := by
    unfold p
    rw [Tandem.reach_time,min_eq_left (by omega)]
  obtain ⟨v,pass,time⟩ := receive_width p h start
  obtain ⟨_,q,ok,sync,state,runs⟩ := p.receive_state pass depth
  rw [start] at time
  exact ⟨v,q,pass,ok,time,sync,state,runs⟩

/-- The original twelve packets on the empty input, with no premise
on either the start position or the word sequence. -/
theorem checked_plan (a b : ℕ) :
    let p := Tandem.reach (Points.antichain 0) a b (widthBoundary 0)
    ∃ v, p.receive (plan 66283) = some v ∧
      v.acc.steps = widthBoundary 0 + finishCost 66283 0 := by
  have h := (emptyCore_iff (Points.antichain 0)).mpr (Points.antichain_cover 0)
  obtain ⟨v,_,pass,_,time,_⟩ := checked_width _ h a b 0
  rw [← submission_zero]
  exact ⟨v,pass,time⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
