import HasseEntryDistance
import HasseMachineCutoff

/-! Remove the measured approach to the first call from the terminating
trace. This gives the original, unaccelerated transition relation all
the way from the grid to halt with a scalar clock. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem entry_drop_prefix {L : Type} {P : Program Bus L} {i j : Option L}
    {s t u : Store Bus} {a b : ℕ}
    (first : Trace P i s j t a) (all : Trace P i s none u b) :
    a ≤ b ∧ Trace P j t none u (b-a) := by
  induction first generalizing b with
  | refl => exact ⟨Nat.zero_le _, all⟩
  | step e _ ih =>
    cases all with
    | step f tail =>
      rw [e] at f
      cases f
      obtain ⟨le, tr⟩ := ih tail
      exact ⟨Nat.succ_le_succ le, by rw [Nat.succ_sub_succ_eq_sub]; exact tr⟩

def entryToHalt (n : ℕ) := antichainPaired n - entryDistance n

theorem literal_entry_trace (I : Input) (h : (Exec.core I).length = 0) :
    Trace pairedCode (some pairedSite.beginAt) (before I ⟨0,0,0⟩) none
      (slots [] [] [] (encodeCount I.n.factorial)) (entryToHalt I.n) := by
  have tr := paired_exact I
  rw [(zero_clocks I h).1, emptyCore_count I h] at tr
  exact (entry_drop_prefix (first_entry I h) tr).2

/-- Exactly one iterate of Mathlib's compiled transition from the
internal label reaches a halted configuration. Even the proposed
contents of the scratch stacks are arbitrary on the left. -/
theorem literal_entry_steps (I : Input) (h : (Exec.core I).length = 0)
    (steps : ℕ) (final : Store Bus) :
    (flip bind (Turing.TM2.step (fun r => compile (pairedCode r))))^[steps]
      (some (cfg (some pairedSite.beginAt) (before I ⟨0,0,0⟩))) = some (cfg none final) ↔
    steps = entryToHalt I.n ∧ final = slots [] [] [] (encodeCount I.n.factorial) := by
  have tr := literal_entry_trace I h
  constructor
  · intro run
    have same := (Trace.of_steps (p := pairedCode) run).halt_length tr
    rw [same, tr.steps] at run
    exact ⟨same, congrArg (fun c : Config Bus (Label pairedBody.Lbl) => c.stk)
      (Option.some.inj run.symm)⟩
  · rintro ⟨rfl, rfl⟩
    exact tr.steps

/-- Every budget, including the one-step miss and every surplus.
There is no search, proposed schedule or reference to the jump here. -/
theorem literal_entry_halt (I : Input) (h : (Exec.core I).length = 0)
    (fuel spare : ℕ) (word : List Bool) :
    entryView pairedSite I ⟨0,0,0⟩ fuel = (spare, none, slots [] [] [] word) ↔
      entryToHalt I.n + spare = fuel ∧ word = encodeCount I.n.factorial := by
  have tr := literal_entry_trace I h
  rw [← callCells_eq I ⟨0,0,0⟩] at tr
  exact Replay.view_halt_iff tr fuel spare word

theorem literal_entry_zero (fuel spare : ℕ) (word : List Bool) :
    entryView pairedSite (Points.antichain 0) ⟨0,0,0⟩ fuel =
      (spare, none, slots [] [] [] word) ↔
    54806021878359603266699481585837822 + spare = fuel ∧ word = encodeCount 1 := by
  have h := (emptyCore_iff _).mpr (Points.antichain_cover 0)
  have price : entryToHalt 0 = 54806021878359603266699481585837822 := by decide
  rw [← price]
  exact literal_entry_halt _ h fuel spare word

end HasseCounting.Stack.SampleSweep.Segment
