import HasseStepMeter
import HasseFirstVisit

/-! Observe the original controller from the first accepted tuple.
Only the serialized input stacks and the observer are used at runtime.
Every instruction, including the entire wide middle, is issued. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev PairedWatch (A : Type) := Replay.Watch Bus (Label pairedBody.Lbl) A

private theorem entry_stops (I : Input) :
    Replay.Stops pairedCode (some pairedSite.beginAt) (callCells I (firstCut I)) := by
  obtain ⟨_, _, _, tr⟩ := first_suffix I
  exact ⟨_, _, tr⟩

variable {A : Type}

def walkEntry (I : Input) (f : PairedWatch A) (a : A) :=
  Replay.walk pairedCode (Replay.meter f) (0, a) (some pairedSite.beginAt)
    (callCells I (firstCut I)) (entry_stops I)

/-- Bounded part of exactly the same one-pass run as walkEntry. -/
def scanEntry (I : Input) (f : PairedWatch A) (a : A) (ticks : ℕ) :=
  Replay.scan pairedCode (Replay.meter f) ticks (0, a) (some pairedSite.beginAt)
    (callCells I (firstCut I))

/-- The observed number of instructions plus the actual approach
length is the full paired time. The observer also sees later visits. -/
theorem walk_entry (I : Input) (f : PairedWatch A) (a : A) :
    let r := walkEntry I f a
    let s := Replay.store (callCells I (firstCut I))
    let t := slots (K := Private) [] [] [] (encodeCount (count I))
    (∃ n, Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      (some pairedSite.beginAt) s n ∧ r.1.1 + n = pairedTicks I) ∧
    r.2.1 = none ∧ Replay.store r.2.2 = t ∧
    (Replay.pulse pairedCode f)^[r.1.1] (a, some (cfg (some pairedSite.beginAt) s)) =
      (r.1.2, some (cfg none t)) := by
  obtain ⟨n, le, front, tail⟩ := first_suffix I
  obtain ⟨ticks, halted, stackFile, steps⟩ := Replay.metered_steps tail f a
  change (walkEntry I f a).1.1 = pairedTicks I - n at ticks
  refine ⟨⟨n, front, by rw [ticks, Nat.sub_add_cancel le]⟩, halted, stackFile, ?_⟩
  rw [ticks]
  exact steps

theorem walk_antichain (I : Input) (h : (Exec.core I).length = 0)
    (f : PairedWatch A) (a : A) :
    let r := walkEntry I f a
    r.1.1 = entryToHalt I.n ∧ r.2.1 = none ∧
      Replay.store r.2.2 = slots [] [] [] (encodeCount I.n.factorial) := by
  have tr := literal_entry_trace I h
  have cut : firstCut I = ⟨0,0,0⟩ := by rw [firstCut, zero_indices I h]; rfl
  rw [← callCells_eq I ⟨0,0,0⟩, ← cut] at tr
  obtain ⟨ticks, halted, stackFile, _⟩ := Replay.metered_steps tr f a
  exact ⟨ticks, halted, stackFile⟩

/-- This is a statement about the unbounded loop. The proof reduces
only the scalar time, never the loop on the left. -/
theorem walk_entry_zero (f : PairedWatch A) (a : A) :
    let r := walkEntry (Points.antichain 0) f a
    r.1.1 = 54806021878359603266699481585837822 ∧ r.2.1 = none ∧
      Replay.store r.2.2 = slots [] [] [] (encodeCount 1) := by
  have price : entryToHalt 0 = 54806021878359603266699481585837822 := by decide
  rw [← price]
  exact walk_antichain _ ((emptyCore_iff _).mpr (Points.antichain_cover 0)) f a

end HasseCounting.Stack.SampleSweep.Segment
