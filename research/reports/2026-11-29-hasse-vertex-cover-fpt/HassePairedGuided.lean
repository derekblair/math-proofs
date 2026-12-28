import HassePairedPackets

/-! Every complete accepted stream has exactly the observations of
the original paired program. The producer supplies such a stream for
every input and depth, without a clock or a success assumption. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def CompletePackets (I : Input) (xs : List Packet) (u : Active) : Prop :=
  xs.foldl (acceptPacket pairedCode pairedMatch) (some (origin I)) = some u ∧ u.pc = none

theorem packets_complete {I : Input} {xs : List Packet} {u : Active}
    (ok : CompletePackets I xs u) :
    (∀ x ∈ xs, x.2.Solid) ∧ xs.flatMap Packet.words = allCodes I ∧
    memory u.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
    ∀ (A : Type) (f : PairedWatch A) (a : A), ∃ r,
      watchSupply pairedCode (fun b x => f b x.edge.1 x.edge.2) (xs.flatMap Packet.words)
        (origin I) a = some (r,(walkPaired I f a).1.2) ∧
      (xs.map Prod.snd).foldl (ReaderState.visit pairedCode) (some (origin I)) = some r ∧
      r.pc = none ∧ memory r.stacks 0 = memory u.stacks 0 := by
  obtain ⟨es,links,words,observe⟩ := packets_watch ok.1
  change Replay.Linked pairedCode (cfg (some .header) (memory (boot I) 0)) es
    (cfg u.pc (memory u.stacks 0)) at links
  rw [boot_eq,ok.2] at links
  obtain ⟨same,last⟩ := (paired_log_iff I es _).mp links
  subst es
  refine ⟨(packets_ok ok.1).1,words.symm,last,?_⟩
  intro A f a
  obtain ⟨r,pass,literal,final⟩ := observe A (fun b x => f b x.edge.1 x.edge.2)
    (fun b e => f b e.1 e.2) (by intros; rfl) a
  rw [paired_log_fold I f a] at pass
  refine ⟨r,pass,?_,?_,?_⟩
  · rw [ReaderState.fold_eq,List.flatMap_map]
    exact literal
  · exact (congrArg (fun c => c.l) final).trans ok.2
  · exact congrArg (fun c => c.stk) final

theorem guided_pair (I : Input) (depth : ℕ) :
    let p := guidedPair I depth
    p.1.pc = none ∧ p.2 = some p.1 ∧
      memory p.1.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      p.1.acc.steps = pairedTicks I ∧
      p.1.acc.runs = (walkPaired I countRuns WordRuns.start).1.2 ∧
      (∀ z, p.1.acc.hits z = ((allCodes I).filter (· == z)).length) ∧
      ∃ xs, CompletePackets I xs p.1 := by
  obtain ⟨halt,same,valid,xs,pass⟩ := send_packets depth (origin I) (aligned_start I)
  obtain ⟨out,time,hits⟩ := valid.counts.done halt
  exact ⟨halt,same,out,time.trans (capture_all I).2,runs_halt valid halt,hits,xs,pass,halt⟩

/-- The quantifier over observers includes recording both complete
configurations at each position. No action histogram is used to
reconstruct the order of the instructions. -/
theorem guided_observation (I : Input) (depth : ℕ) :
    let p := guidedPair I depth
    ∃ xs, CompletePackets I xs p.1 ∧ p.2 = some p.1 ∧
      xs.flatMap Packet.words = (walkPaired I capture []).1.2.reverse ∧
      ∀ (A : Type) (f : PairedWatch A) (a : A), ∃ r,
        watchSupply pairedCode (fun b x => f b x.edge.1 x.edge.2)
          (xs.flatMap Packet.words) (origin I) a = some (r,(walkPaired I f a).1.2) ∧
        r.pc = none ∧ memory r.stacks 0 = memory p.1.stacks 0 := by
  obtain ⟨_,same,_,_,_,_,xs,ok⟩ := guided_pair I depth
  obtain ⟨_,words,_,all⟩ := packets_complete ok
  refine ⟨xs,ok,same,words.trans (capture_all I).1.symm,?_⟩
  intro A f a
  obtain ⟨r,pass,_,halt,last⟩ := all A f a
  exact ⟨r,pass,halt,last⟩

theorem empty_guided (depth : ℕ) :
    let I := Points.antichain 0
    let p := guidedPair I depth
    p.2 = some p.1 ∧ p.1.pc = none ∧
      p.1.acc.steps = 54806021878359603266699481585837885 ∧
      memory p.1.stacks 0 = slots [] [] [] (encodeCount 1) ∧
      ∃ xs, CompletePackets I xs p.1 := by
  let I := Points.antichain 0
  have time : pairedTicks I = pairedMinimum := (paired_minimum I).2.mpr rfl
  have empty := (emptyCore_iff I).mpr (Points.antichain_cover 0)
  obtain ⟨halt,same,out,steps,_,_,full⟩ := guided_pair I depth
  rw [emptyCore_count I empty] at out
  exact ⟨same,halt,steps.trans time,out,full⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
