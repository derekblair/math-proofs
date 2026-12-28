import HasseGuideAcceptance
import HasseStrictIndex
import HasseAntichainClock

/-! One stream from the header to first halt. Compute the two outer
budgets from the input length, keep all twelve middle packets and start
the suffix with exactly the file and counters returned by the reader. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open HasseVertexCoverFPT

def throughWidth (I : Input) (depth : ℕ) :=
  strictSlice pairedCode pairedMatch depth (widthBoundary I.n) (origin I) ++ submission 66283 I.n

theorem through_width (I : Input) (h : (Exec.core I).length = 0) (depth : ℕ) :
    ∃ v, (throughWidth I depth).foldl (acceptPacket pairedCode pairedMatch)
        (some (origin I)) = some v ∧ Aligned I v ∧ v.pc = some builder.stop ∧
      v.acc.steps = widthBoundary I.n + finishCost 66283 I.n := by
  obtain ⟨v,pass,label,time⟩ := unchanged I h depth 0
  have ok : (throughWidth I depth).foldl (acceptPacket pairedCode pairedMatch)
      (some (origin I)) = some v := by
    rw [throughWidth,List.foldl_append,strictSlice_travel]
    exact pass
  exact ⟨v,ok,((aligned_start I).retry_sound (strict_retry ok)).1,label,time⟩

/-- A rejection preserves the rejected prefix for diagnosis. The
theorem below rules out this branch on inputs with empty core. -/
def withWidth (I : Input) (a b : ℕ) : List Packet :=
  let xs := throughWidth I a
  match xs.foldl (acceptPacket pairedCode pairedMatch) (some (origin I)) with
  | none => xs
  | some v => xs ++ strictSlice pairedCode pairedMatch b (antichainPaired I.n - v.acc.steps) v

theorem with_width (I : Input) (h : (Exec.core I).length = 0) (a b : ℕ) :
    let xs := withWidth I a b
    ∃ u, CompletePackets I xs u ∧ u.acc.steps = antichainPaired I.n ∧
      memory u.stacks 0 = slots [] [] [] (encodeCount I.n.factorial) ∧
      xs.flatMap Packet.words = allCodes I := by
  obtain ⟨v,pass,valid,_,_⟩ := through_width I h a
  obtain ⟨u,last,done,time,_⟩ :=
    valid.strictSlice pairedMatch b (antichainPaired I.n - v.acc.steps)
  have len := (paired_log I).2.trans (zero_clocks I h).1
  have fits := valid.le.trans_eq len
  rw [len,Nat.add_sub_of_le fits,min_self] at time
  have ok : CompletePackets I (withWidth I a b) u := by
    refine ⟨?_,done.halt_iff.mpr (time.trans len.symm)⟩
    simp only [withWidth,pass,List.foldl_append]
    exact last
  obtain ⟨_,words,out,_⟩ := packets_complete ok
  rw [emptyCore_count I h] at out
  exact ⟨u,ok,time,out,words⟩

theorem with_width_index (I : Input) (h : (Exec.core I).length = 0) (a b : ℕ) :
    let xs := withWidth I a b
    let get := lookupPackets pairedCode pairedMatch (origin I) xs
    (∀ j, get j = none ↔ antichainPaired I.n ≤ j) ∧
      ∀ j < antichainPaired I.n, ∃ x, get j = some x ∧
        CompiledAt I j x ∧ readWord xs j = some x.code := by
  obtain ⟨_,ok,_,_,words⟩ := with_width I h a b
  have size : ((withWidth I a b).flatMap Packet.words).length = antichainPaired I.n := by
    rw [words,(capture_all I).2,(zero_clocks I h).1]
  constructor
  · intro j
    rw [packet_miss (aligned_start I) ok.1 j,size]
  · intro j lt
    obtain ⟨x,hit,step,word⟩ := packet_lookup (aligned_start I) ok.1 j (by rw [size]; exact lt)
    rw [show (origin I).acc.steps = 0 from rfl,Nat.zero_add] at step
    exact ⟨x,hit,step,(readWord_eq _ _).trans word⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
