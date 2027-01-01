import HasseGuideStream
import HasseObserveGaps
import HasseDoubleUnion

/-! An observer can read both complete configurations, or use just the
addressed actions of each instruction. Its order is independent of the
submission order, overlaps and choice of gaps. These are specifications
of the consumer, not receipts of any particular execution. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.PacketObserver
open HasseVertexCoverFPT Replay.Batch WidthPackets
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {A : Type}

/-- Use the antichain length formula. Neither the paired log nor
its length by execution is an input to either observer. -/
def run (I : Input) (a b : ℕ) (xs : Issued.Ranges) (o : StepObserver A) (z : A) :=
  let get := lookupPackets pairedCode pairedMatch (origin I) (withWidth I a b)
  observe I a b (antichainPaired I.n) get o xs z

theorem run_eq (I : Input) (h : (Exec.core I).length = 0) (a b : ℕ)
    (xs : Issued.Ranges) (o : StepObserver A) (z : A) :
    run I a b xs o z = (Issued.count (antichainPaired I.n) xs).map
      (fun n => (n,(pairedLog I).foldl o.edge z)) := by
  obtain ⟨_,ok,_⟩ := with_width I h a b
  dsimp only [run]
  rw [← (zero_clocks I h).1]
  exact observe_complete (reads_packets ok) a b o xs z

theorem configurations (I : Input) (h : (Exec.core I).length = 0) (a b : ℕ)
    (xs : Issued.Ranges) (f : PairedWatch A) (z : A) :
    run I a b xs (.configs f) z = (Issued.count (antichainPaired I.n) xs).map
      (fun n => (n,(walkPaired I f z).1.2)) := by
  rewrite [run_eq I h,← paired_log_fold I f z]; rfl

/-- Stop after the last width drain. For each prefix of the schedule,
issue only the residual interval directly and use the strict packet
index at every other position, in chronological order. -/
def width (a b n : ℕ) (o : StepObserver A) (z : A) :=
  let I := Points.antichain 0
  let get := lookupPackets pairedCode pairedMatch (origin I) (throughWidth I a)
  observe I a b Doubling.stop get o (Doubling.windows n) z

theorem width_eq (a b n : ℕ) (le : n ≤ 350) (o : StepObserver A) (z : A) :
    width a b n o z = some
      (Doubling.stop - (Doubling.cut 350 - Doubling.cut n),
       ((pairedLog (Points.antichain 0)).take Doubling.stop).foldl o.edge z) := by
  let I := Points.antichain 0
  have h := (emptyCore_iff I).mpr (Points.antichain_cover 0)
  obtain ⟨v,pass,valid,_,time⟩ := through_width I h a
  have stop : v.acc.steps = Doubling.stop := time
  have read := reads_prefix pass
  rw [stop] at read
  have fits : Doubling.stop ≤ pairedTicks I :=
    stop.symm.le.trans (valid.le.trans_eq (paired_log I).2)
  dsimp only [width]
  rw [observe_eq read fits,(Doubling.prefix_count n le).1,Option.map_some]

end HasseCounting.Stack.SampleSweep.Segment.Witness.PacketObserver
