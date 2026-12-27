import HasseSquareRows
import HasseEntryWalk

/-! Run through the actual width setup and stop after any chosen
number of square rows. Resume with the same observer and sparse cells. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def squareAt (n i : ℕ) := entryFrontTicks n + squareTicks 66283 n i

variable {A : Type}

/-- Bounded part of exactly the same one-pass run as walkEntry. -/
def scanEntry (I : Input) (f : PairedWatch A) (a : A) (ticks : ℕ) :=
  Replay.scan pairedCode (Replay.meter f) ticks (0, a) (some pairedSite.beginAt)
    (callCells I (firstCut I))

theorem entry_square (I : Input) (h : (Exec.core I).length = 0)
    (i : ℕ) (le : i ≤ 66283*(I.n+1)) (f : PairedWatch A) (a : A) :
    let r := scanEntry I f a (squareAt I.n i)
    let d := firstCut I
    r.1.1 = squareAt I.n i ∧ r.2.1.isSome = true ∧
    Replay.store r.2.2 = wire.embed (before I d)
      (squareState (context I d.index) (limit I) (bit I d.index) 66283 i) ∧
    ∃ ok : Replay.Stops pairedCode r.2.1 r.2.2,
      walkEntry I f a = Replay.walk pairedCode (Replay.meter f) r.1 r.2.1 r.2.2 ok := by
  let d := firstCut I
  obtain ⟨l, front⟩ := entry_width_trace pairedSite I h d
    (squareState (context I d.index) (limit I) (bit I d.index) 66283 i)
    (squareTicks 66283 I.n i)
    (fun w => width_rows w (context I d.index) (limit I) (bit I d.index) 66283 i le)
  have full := literal_entry_trace I h
  have cut : d = ⟨0,0,0⟩ := by rw [show d = firstCut I from rfl, firstCut, zero_indices I h] <;> rfl
  rw [← cut, ← callCells_eq I d] at full
  rw [← callCells_eq I d] at front
  obtain ⟨bound, _⟩ := entry_drop_prefix front full
  have meter := Replay.scan_meter front f a 0 _ rfl
  have ticks := congrArg (fun z => z.1.1) meter
  simp only [Nat.zero_add] at ticks
  obtain ⟨pc, stacks, _⟩ := Replay.scan_steps front (Replay.meter f) (0, a) _ rfl
  rw [callCells_eq I d] at stacks
  have live := congrArg Option.isSome pc
  exact ⟨ticks, live, stacks, Replay.walk_pause full bound (Replay.meter f) (0, a)⟩

end HasseCounting.Stack.SampleSweep.Segment
