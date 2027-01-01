import HasseScanInterior
import HasseStrictSlice
import HassePairedGaps

/-! A second grouped reader for a single scan. Compare the strict
packet stream with the original live band traversal in order. Inside
a scan each packet has one row. Reject any other row count before
converting its bands to runs, without iterating over columns. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Interior
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def strips (x : Packet) : List Strip :=
  x.2.runs.map fun b => .repeated (b.1.size 0) b.2

def singleRows (xs : List Packet) : Option Runs :=
  if xs.all (fun x => x.2.count == 1) then some (encode (xs.flatMap strips)) else none

private theorem expand_strips (xs : List Packet) (one : ∀ x ∈ xs, x.2.count = 1) :
    (xs.flatMap strips).flatMap Strip.words = xs.flatMap Packet.words := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head : (strips x).flatMap Strip.words = x.words := by
      rw [strips,List.flatMap_map,Packet.words,Tile.expand,one x List.mem_cons_self]
      change _ = ([0] : List ℕ).flatMap (fun i => Replay.Batch.expand i x.2.runs)
      rewrite [List.flatMap_singleton]; rfl
    have tail := ih (fun y h => one y (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons,List.flatMap_append,head,tail,List.flatMap_cons]

theorem singleRows_spec {xs : List Packet} {rs : Runs} (ok : singleRows xs = some rs) :
    unpack rs = xs.flatMap Packet.words := by
  unfold singleRows at ok
  split at ok
  · rename_i pass
    rw [← Option.some.inj ok,unpack_encode]
    exact expand_strips xs (fun x h => beq_iff_eq.mp (List.all_eq_true.mp pass x h))
  · contradiction

/-- Independently generate bounded packets, strictly consume them,
and compare both the complete configuration and the exact sequence.
Agreement of the expanded words does not require single-row packets. -/
theorem strict_replay {I : Input} {keep : ℕ → Bool} {r : Recorder I keep}
    {a : Passage r} {lo hi fuel : ℕ} (ok : readGap r lo hi fuel = some a) (depth : ℕ) :
    let ps := strictSlice pairedCode pairedMatch depth (hi-lo) r.state
    ∃ u, ps.foldl (acceptPacket pairedCode pairedMatch) (some r.state) = some u ∧
      u.acc.steps = hi ∧
      cfg u.pc (memory u.stacks 0) = cfg a.next.state.pc (memory a.next.state.stacks 0) ∧
      ps.flatMap Packet.words = unpack (encode a.parts) ∧
      ∀ rs, singleRows ps = some rs → unpack rs = unpack (encode a.parts) := by
  intro ps
  obtain ⟨left,pos,right,len,_⟩ := complete ok
  obtain ⟨u,pass,valid,time,words⟩ := r.valid.path.strictSlice pairedMatch depth (hi-lo)
  have fits := a.next.valid.path.le.trans_eq (paired_log I).2
  rw [right] at fits
  rw [left,Nat.add_sub_of_le pos.le,(paired_log I).2,min_eq_left fits] at time
  have same : ps.flatMap Packet.words = unpack (encode a.parts) := by
    rw [unread,List.map_drop] at words
    change ps.flatMap Packet.words = ((allCodes I).drop r.state.acc.steps).take (hi-lo) at words
    rw [unpack_encode] at len ⊢
    rwa [a.order,← len,List.take_left] at words
  exact ⟨u,pass,time,Recorder.same_config valid a.next.valid.path (time.trans right.symm),
    same,fun _ h => (singleRows_spec h).trans same⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Interior
