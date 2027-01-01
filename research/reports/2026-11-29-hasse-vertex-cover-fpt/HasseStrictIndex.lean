import HasseStrictRepack
import HassePacketLookup
import HasseSoloRun

/-! Index regenerated packets after checking them strictly. All offsets
use the saved bands, including on a submission rejected by the original
strict reader. A check of the proposed words is separate from indexing
a window specified by duration alone. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input}

/-- Repacking preserves both configurations at every position. The
chosen file may differ from the one reached by the retrying reader. -/
theorem Tandem.strict_index (p : Tandem I) (depth : ℕ) {xs : List Packet} {v : Active}
    (pass : p.receive xs = some v) :
    let ys := p.repack depth xs
    let get := lookupPackets pairedCode pairedMatch p.lead.state ys
    ∃ u, ys.foldl (acceptPacket pairedCode pairedMatch) (some p.lead.state) = some u ∧
      ys.flatMap Packet.words = xs.flatMap Packet.words ∧
      u.acc.steps = v.acc.steps ∧ u.acc.runs = v.acc.runs ∧
      cfg u.pc (memory u.stacks 0) = cfg v.pc (memory v.stacks 0) ∧
      (∀ j, get j = none ↔ Tandem.durationOf xs ≤ j) ∧
      ∀ j < Tandem.durationOf xs, ∃ x, get j = some x ∧
        CompiledAt I (p.time+j) x ∧ WidthPackets.readWord xs j = some x.code := by
  let ys := p.repack depth xs
  have same : ys.flatMap Packet.words = xs.flatMap Packet.words :=
    (Tandem.sameWords_iff _ _).mp ((p.repack_iff depth xs).mpr ⟨v,pass⟩)
  obtain ⟨u,ok,_,_⟩ := p.repack_spec depth xs
  obtain ⟨a,left⟩ := p.lead.valid.retry_sound (strict_retry ok)
  obtain ⟨b,right⟩ := p.lead.valid.retry_sound (xs := xs) (eq := pairedMatch) pass
  rw [show (p.repack depth xs).flatMap Packet.words = _ from same] at left
  have rest := List.append_cancel_left (left.symm.trans right)
  have size := congrArg List.length rest
  simp only [unread,List.length_map,List.length_drop] at size
  have time : u.acc.steps = v.acc.steps := by
    have lo := a.le
    have hi := b.le
    omega
  refine ⟨u,ok,same,time,?_,Recorder.same_config a b time,?_,?_⟩
  · rw [a.counts.runs_prefix,b.counts.runs_prefix,time]
  · intro j
    rw [packet_miss p.lead.valid ok j,same,Tandem.durationOf_eq]
  · intro j lt
    rw [Tandem.durationOf_eq,← same] at lt
    obtain ⟨x,hit,step,word⟩ := packet_lookup p.lead.valid ok j lt
    refine ⟨x,hit,step,?_⟩
    rw [WidthPackets.readWord_eq,← same]
    exact word

/-- No word list or stopping time is supplied. Obtain the duration by
a grouped run and independently regenerate a strict index from the header. -/
def strictRun (I : Input) (depth other : ℕ) :=
  strictSlice pairedCode pairedMatch other (solo I depth).acc.steps (origin I)

theorem strict_run (I : Input) (depth other : ℕ) :
    let xs := strictRun I depth other
    let get := lookupPackets pairedCode pairedMatch (origin I) xs
    ∃ u, CompletePackets I xs u ∧
      memory u.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      u.acc.steps = pairedTicks I ∧ xs.flatMap Packet.words = allCodes I ∧
      (∀ j, get j = none ↔ pairedTicks I ≤ j) ∧
      ∀ j < pairedTicks I, ∃ x, get j = some x ∧ CompiledAt I j x ∧
        (allCodes I)[j]? = some x.code := by
  have start := aligned_start I
  obtain ⟨u,pass,valid,time,_⟩ :=
    start.strictSlice pairedMatch other (solo I depth).acc.steps
  rw [show (origin I).acc.steps = 0 from rfl,Nat.zero_add,(solo_halt I depth).2.2.1,
    (paired_log I).2,min_self] at time
  have full : CompletePackets I (strictRun I depth other) u :=
    ⟨pass,valid.halt_iff.mpr (time.trans (paired_log I).2.symm)⟩
  obtain ⟨_,words,out,_⟩ := packets_complete full
  refine ⟨u,full,out,time,words,?_,?_⟩
  · intro j
    rw [packet_miss start full.1 j,words,(capture_all I).2]
  · intro j lt
    rw [← (capture_all I).2,← words] at lt
    obtain ⟨x,hit,step,word⟩ := packet_lookup start full.1 j lt
    rw [words] at word
    rw [show (origin I).acc.steps = 0 from rfl,Nat.zero_add] at step
    exact ⟨x,hit,step,word⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
