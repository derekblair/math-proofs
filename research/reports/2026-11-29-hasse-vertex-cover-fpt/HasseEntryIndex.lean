import HasseStepIndex
import HasseEntryWalk

/-! Every index up to the measured halt, without a proposed clock.
Expose the actual transition, the change to the observer and the
remaining run from the identical sparse checkpoint. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {A : Type}

theorem walk_entry_trace (I : Input) (f : PairedWatch A) (a : A) :
    Trace pairedCode (some pairedSite.beginAt) (Replay.store (callCells I (firstCut I)))
      none (slots [] [] [] (encodeCount (count I))) (walkEntry I f a).1.1 := by
  obtain ⟨_, _, _, tail⟩ := first_suffix I
  have time := (Replay.metered_steps tail f a).1
  unfold walkEntry
  rw [time]
  exact tail

theorem entry_step (I : Input) (f : PairedWatch A) (a : A) {k : ℕ}
    (lt : k < (walkEntry I f a).1.1) :
    let r := scanEntry I f a k
    let u := scanEntry I f a (k+1)
    Turing.TM2.step (fun l => compile (pairedCode l)) (Replay.asConfig r) =
      some (Replay.asConfig u) ∧
    u.1.1 = r.1.1+1 ∧ u.1.2 = f r.1.2 (Replay.asConfig r) (Replay.asConfig u) := by
  obtain ⟨step, obs⟩ := Replay.scan_step (walk_entry_trace I f a) lt (Replay.meter f) (0, a)
  exact ⟨step, congrArg Prod.fst obs, congrArg Prod.snd obs⟩

theorem entry_distinct (I : Input) (f : PairedWatch A) (a : A) {i j : ℕ}
    (hi : i ≤ (walkEntry I f a).1.1) (hj : j ≤ (walkEntry I f a).1.1)
    (same : Replay.asConfig (scanEntry I f a i) = Replay.asConfig (scanEntry I f a j)) :
    i = j :=
  Replay.scan_injective (walk_entry_trace I f a) hi hj (Replay.meter f) (0, a) same

theorem entry_pause (I : Input) (f : PairedWatch A) (a : A) {k : ℕ}
    (le : k ≤ (walkEntry I f a).1.1) :
    let r := scanEntry I f a k
    ∃ ok : Replay.Stops pairedCode r.2.1 r.2.2,
      walkEntry I f a = Replay.walk pairedCode (Replay.meter f) r.1 r.2.1 r.2.2 ok :=
  Replay.walk_pause (walk_entry_trace I f a) le (Replay.meter f) (0, a)

/-- The measured duration is also the exact saturation threshold
of the bounded observer, including its accumulated value. -/
theorem entry_finished (I : Input) (f : PairedWatch A) (a : A) (k : ℕ) :
    scanEntry I f a k = walkEntry I f a ↔ (walkEntry I f a).1.1 ≤ k :=
  Replay.scan_finished (walk_entry_trace I f a) k (Replay.meter f) (0, a)

end HasseCounting.Stack.SampleSweep.Segment
