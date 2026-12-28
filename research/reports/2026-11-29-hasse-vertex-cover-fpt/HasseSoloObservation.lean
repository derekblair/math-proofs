import HasseSoloRun
import HassePacketRecord
import HassePacketTandem

/-! A single grouped run and the unaccelerated instruction check.
The witness in the theorem is the actual grouping of the recorder.
The executable projection needs neither the witness nor the clock. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Each prefix passes strictly. Thus no packet of this particular
stream requires a retry, even at a cut before the first halt. -/
theorem strict_cut {I : Input} {s : Active} {xs : List Packet}
    (pass : CompletePackets I xs s) (pre rest : List Packet) (cut : xs = pre ++ rest) :
    ∃ v, pre.foldl (acceptPacket pairedCode pairedMatch) (some (origin I)) = some v ∧
      (Tandem.start I).receive pre = some v ∧
      rest.foldl (acceptPacket pairedCode pairedMatch) (some v) = some s := by
  have all := pass.1
  rw [cut,List.foldl_append] at all
  cases first : pre.foldl (acceptPacket pairedCode pairedMatch) (some (origin I)) with
  | none =>
    rw [first] at all
    obtain ⟨_,_,bad,_⟩ := packets_ok all
    contradiction
  | some v =>
    rw [first] at all
    exact ⟨v,rfl,strict_retry first,all⟩

/-- One witness works simultaneously for all individual lookup
depths, all cuts between packets and the very last step into halt. -/
theorem solo_observation (I : Input) (depth : ℕ) :
    let s := solo I depth
    ∃ xs : List Packet, (recordAll I depth).acc.reverse = xs.map Prod.snd ∧
      CompletePackets I xs s ∧ (Tandem.start I).receive xs = some s ∧
      (∀ other, ∃ q, (xs.map Prod.snd).foldl (Tandem.consume other)
          (some (Tandem.start I)) = some q ∧ q.lead.state.pc = none) ∧
      (∀ pre rest : List Packet, xs = pre ++ rest → ∀ other, ∃ v q,
        pre.foldl (acceptPacket pairedCode pairedMatch) (some (origin I)) = some v ∧
        (pre.map Prod.snd).foldl (Tandem.consume other) (some (Tandem.start I)) = some q ∧
        q.time = v.acc.steps ∧
        cfg q.lead.state.pc (memory q.lead.state.stacks 0) = cfg v.pc (memory v.stacks 0)) ∧
      ∀ lookup i, i < s.acc.steps → ∃ x,
        inspectAt I lookup i = some x ∧ CompiledAt I i x ∧
        (xs.flatMap Packet.words)[i]? = some x.code := by
  obtain ⟨xs,record,pass⟩ := recorded_packets I depth
  rw [solo_pair] at pass
  have fast : (Tandem.start I).receive xs = some (solo I depth) := strict_retry pass.1
  refine ⟨xs,record,pass,fast,?_,?_,?_⟩
  · intro other
    exact ((Tandem.start I).receive_exact xs other).mp ⟨_,fast,pass.2⟩
  · intro pre rest cut other
    obtain ⟨v,strict,ok,_⟩ := strict_cut pass pre rest cut
    obtain ⟨_,q,checked,time,state,_⟩ := (Tandem.start I).receive_state ok other
    exact ⟨v,q,strict,checked,time,state⟩
  · intro lookup i lt
    have bound : i < pairedTicks I := lt_of_lt_of_eq lt (solo_halt I depth).2.2.1
    rw [(packets_complete pass).2.1]
    exact inspect_compiled I lookup i bound

end HasseCounting.Stack.SampleSweep.Segment.Witness
