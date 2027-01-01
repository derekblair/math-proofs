import HassePacketExact
import HasseTandemRun

/-! The packet checker and the two-cursor individual checker have
the same acceptance criterion at every handoff. This is for a given
submission and its given guides, with no search over encodings. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input}

def receive (p : Tandem I) (xs : List Packet) :=
  xs.foldl (retryPacket pairedCode pairedMatch) (some p.lead.state)

/-- Test a prefix by prescribing its unconsumed suffix. Both executions
start at the same live cut and can resume with a new grouping. -/
theorem receive_stream (p : Tandem I) (xs : List Packet) (depth : ℕ) (tail : List ℕ) :
    (∃ v, p.receive xs = some v ∧ (allCodes I).drop v.acc.steps = tail) ↔
      ∃ q, (xs.map Prod.snd).foldl (consume depth) (some p) = some q ∧
        (allCodes I).drop q.time = tail := by
  rw [consume_stream,List.flatMap_map]
  have pass := p.lead.valid.retry_stream pairedMatch xs tail
  simp only [unread,List.map_drop] at pass
  exact pass

theorem receive_exact (p : Tandem I) (xs : List Packet) (depth : ℕ) :
    (∃ v, p.receive xs = some v ∧ v.pc = none) ↔
      ∃ q, (xs.map Prod.snd).foldl (consume depth) (some p) = some q ∧
        q.lead.state.pc = none := by
  rw [consume_exact,List.flatMap_map]
  have pass := p.lead.valid.retry_exact pairedMatch xs
  rw [unread,List.map_drop] at pass
  exact pass

/-- Both checkers stop at the very same configuration after any
accepted prefix. Compressed representations may differ. -/
theorem receive_state (p : Tandem I) {xs : List Packet} {v : Active}
    (ok : p.receive xs = some v) (depth : ℕ) :
    Aligned I v ∧ ∃ q, (xs.map Prod.snd).foldl (consume depth) (some p) = some q ∧
      q.time = v.acc.steps ∧
      cfg q.lead.state.pc (memory q.lead.state.stacks 0) = cfg v.pc (memory v.stacks 0) ∧
      q.lead.state.acc.runs = v.acc.runs := by
  have valid : Aligned I v :=
    (p.lead.valid.retry_sound (xs := xs) (eq := pairedMatch) ok).1
  obtain ⟨q,pass,suffix⟩ := (p.receive_stream xs depth
    ((allCodes I).drop v.acc.steps)).mp ⟨v,ok,rfl⟩
  have left : q.time ≤ pairedTicks I := q.lead.valid.le.trans_eq (paired_log I).2
  have right : v.acc.steps ≤ pairedTicks I := valid.le.trans_eq (paired_log I).2
  have size := congrArg List.length suffix
  rw [List.length_drop,List.length_drop,(capture_all I).2] at size
  have same : q.lead.state.acc.steps = v.acc.steps := show q.time = v.acc.steps by omega
  refine ⟨valid,q,pass,same,Recorder.same_config q.lead.valid valid same,?_⟩
  rw [q.lead.valid.counts.runs_prefix,valid.counts.runs_prefix,same]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
