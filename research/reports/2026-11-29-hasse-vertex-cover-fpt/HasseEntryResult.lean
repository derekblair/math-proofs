import HasseEntryReplay
import HasseEntryLiteral

/-! The controller needs no proposed total. Use the measured prefix,
the price computed from its stacks and the remaining ordinary time.
Recover the halted store and the adjacent timeout from uncut replay. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem entry_budget (I : Input) (h : (Exec.core I).length = 0) :
    (runEntry I).budget = antichainPaired I.n := by
  obtain ⟨steps, remaining, ok⟩ := antichain_visit I h
  have valid : Valid I ⟨0,0,0⟩ := (checked_entry [] ⟨steps,0,0⟩ [] ok).1
  obtain ⟨marks, _, price⟩ := entry_jump pairedSite I h ⟨0,0,0⟩ valid
  rw [literalCost_eq (empty_clock I h) valid, zero_interpolation I h, antichain_interpolation]
    at price
  dsimp only [runEntry, EntryRun.budget, EntryRun.used, antichainPaired]
  rw [marks]
  omega

/-- Compare the measured approach and the computed local budget to the
direct decomposition of the compiled trace. -/
theorem measured_entry (I : Input) (h : (Exec.core I).length = 0) :
    (runEntry I).first = entryDistance I.n ∧
    (runEntry I).budget - (runEntry I).first = entryToHalt I.n := by
  obtain ⟨steps, price, ok⟩ := antichain_visit I h
  have approach := (checked_entry [] ⟨steps,0,0⟩ [] ok).2
  simp only [entryTime, outside, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at approach
  have tail := literal_entry_trace I h
  have same : steps = entryDistance I.n :=
    Nat.add_left_cancel ((approach.append tail).halt_length ((first_entry I h).append tail))
  have first : (runEntry I).first = entryDistance I.n := by
    change zeroOutside I.n - antichainTail I = _
    omega
  exact ⟨first, by rw [entry_budget I h, first, entryToHalt]⟩

/-- No output, duration, schedule or budget argument. Return the
observed word only after checking the complete halted store. -/
def observeEntry (I : Input) : Option Schedule :=
  if (Exec.core I).length = 0 then
    let r := runEntry I
    r.trial r.budget
  else none

theorem observe_entry (I : Input) (h : (Exec.core I).length = 0) :
    observeEntry I = some ⟨encodeCount I.n.factorial, antichainPaired I.n, []⟩ := by
  simp only [observeEntry, ite_eq_left h]
  rw [entry_trial I h, entry_budget I h, literal_cutoff (paired_exact I),
    (zero_clocks I h).1, emptyCore_count I h, ite_eq_left le_rfl]

theorem entry_short (I : Input) (h : (Exec.core I).length = 0) :
    (runEntry I).trial ((runEntry I).budget-1) = none := by
  have pos : 0 < antichainPaired I.n := by
    unfold antichainPaired zeroOutside
    omega
  rw [entry_trial I h, entry_budget I h, literal_cutoff (paired_exact I), (zero_clocks I h).1,
    ite_eq_right (by omega : ¬ antichainPaired I.n ≤ antichainPaired I.n - 1)]

/-- An instance for the one-bit input. The proof reduces scalar
arithmetic, not the astronomically long list of single steps. -/
theorem observe_entry_zero :
    observeEntry (Points.antichain 0) =
      some ⟨encodeCount 1, 54806021878359603266699481585837885, []⟩ := by
  have h := (emptyCore_iff _).mpr (Points.antichain_cover 0)
  have price : antichainPaired 0 = 54806021878359603266699481585837885 := by decide
  rw [← price]
  exact observe_entry _ h

end HasseCounting.Stack.SampleSweep.Segment
