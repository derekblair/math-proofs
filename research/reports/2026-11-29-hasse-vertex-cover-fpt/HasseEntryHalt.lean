import HasseAntichainDrain

/-! Start the compiled controller at the first instruction of a selected
interpolation and keep running through halt. The local replay receives
neither a return word nor a time for any part of the computation. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def entryView {L : Type} {P : Program Bus L} (site : Site P pairedInterpolation)
    (I : Input) (d : Cut) (fuel : ℕ) :=
  Replay.view P fuel (some site.beginAt) (callCells I d)

variable {L : Type} {P : Program Bus (Label L)} {site : Site P pairedInterpolation}
variable {I : Input} {y : List Bool} {extra last : ℕ}

/-- All stores and labels agree even before the interpolation returns. -/
theorem entry_header (prior : List Cut) (d : Cut) (rest : List Cut)
    (ok : check site I y extra last (prior ++ d :: rest) = true) (fuel : ℕ) :
    Replay.view P (fuel + entryTime I extra prior d) (some .header)
      (Replay.initial Private (encodeInput I)) = entryView site I d fuel := by
  have tr := (checked_entry prior d rest ok).2
  rw [← Replay.initial_eq (K := Private), ← callCells_eq I d] at tr
  exact Replay.view_append tr fuel

/-- The current dispatch is behind us. Only later visits pay the offset. -/
theorem entry_halt (prior : List Cut) (d : Cut) (rest : List Cut)
    (ok : check site I y extra last (prior ++ d :: rest) = true)
    (fuel spare : ℕ) (word : List Bool) :
    entryView site I d fuel = (spare, none, slots [] [] [] word) ↔
      remaining I last d rest 0 + rest.length * extra + spare = fuel ∧ word = y := by
  have tr := check_trace site I y extra last _ (literalCost_clock I) ok
  rw [← Replay.initial_eq (K := Private)] at tr
  rw [← entry_header prior d rest ok, Replay.view_halt_iff tr]
  refine and_congr ?_ Iff.rfl
  simp only [entryTime, remaining, outside, List.map_append, List.sum_append,
    List.length_append, List.map_cons, List.sum_cons, List.length_cons, Nat.sub_zero,
    Nat.add_mul, Nat.succ_mul]
  omega

/-- On an empty core there is just one call. Stop the search at entry,
before computing any coefficient. The unused part of the outside budget
is exactly the time between the return and halt. -/
def antichainTail (I : Input) : ℕ :=
  match seek pairedSite I ⟨0,0,0⟩ (zeroOutside I.n) (some .header)
      (Replay.initial Private (encodeInput I)) with
  | some (spare, _) => spare
  | none => 0

theorem antichain_visit (I : Input) (h : (Exec.core I).length = 0) :
    ∃ steps, antichainTail I + steps = zeroOutside I.n ∧
      check pairedSite I (encodeCount I.n.factorial) 0 (antichainTail I) [⟨steps,0,0⟩] = true := by
  obtain ⟨w, idx, sums, ok, word, _⟩ := paired_schedule I
  rw [zero_indices I h] at idx sums
  have one : ∃ steps, w.cuts = [⟨steps,0,0⟩] := by
    cases cuts : w.cuts with
    | nil => simp [cuts] at idx
    | cons d ds =>
      obtain ⟨steps,j,x⟩ := d
      cases ds with
      | cons => simp [cuts] at idx
      | nil =>
        have index : j = 0 := by simpa [cuts] using idx
        have acc : x = 0 := by simpa [cuts, Loop.subtotal] using sums
        exact ⟨steps, by rw [index, acc]⟩
  obtain ⟨steps, cuts⟩ := one
  rw [cuts] at ok
  rw [word, emptyCore_count I h] at ok
  have time := (check_trace pairedSite I _ 0 w.last _ (empty_clock I h) ok).halt_length
    (paired_exact I)
  rw [(zero_clocks I h).1, antichainPaired] at time
  simp only [outside, List.map_singleton, List.sum_singleton, Nat.mul_zero, Nat.add_zero] at time
  simp only [zero_interpolation I h, antichain_interpolation] at time
  have price : w.last + steps = zeroOutside I.n := Nat.add_right_cancel time
  have run := ok
  rw [check, replay] at run
  simp only [Bool.and_eq_true] at run
  obtain ⟨hit, rest⟩ := run
  obtain ⟨⟨_, valid⟩, store⟩ := (atCall_iff _ _ _ _).mp hit
  have tail := replay_trace pairedSite I (encodeCount I.n.factorial) 0 w.last [] _ _
    (empty_clock I h) rest
  rw [Replay.store_write, store] at tail
  have halt := ((empty_clock I h _ valid).trace pairedSite.placed).append tail
  have target : atCall pairedSite I ⟨0,0,0⟩ (Replay.run pairedCode steps (some .header)
      (Replay.initial Private (encodeInput I))) = true := hit
  have found := seek_cutoff target halt (zeroOutside I.n)
  have left : antichainTail I = w.last := by
    rw [antichainTail, found, ite_eq_left (by omega : steps ≤ zeroOutside I.n)]
    change zeroOutside I.n - steps = w.last
    omega
  exact ⟨steps, by rw [left, price], by rw [left]; exact ok⟩

theorem antichain_entry_header (I : Input) (h : (Exec.core I).length = 0) (fuel : ℕ) :
    Replay.view pairedCode (fuel + (zeroOutside I.n - antichainTail I)) (some .header)
      (Replay.initial Private (encodeInput I)) = entryView pairedSite I ⟨0,0,0⟩ fuel := by
  obtain ⟨steps, price, ok⟩ := antichain_visit I h
  have a := entry_header [] ⟨steps,0,0⟩ [] ok fuel
  simp only [entryTime, outside, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at a
  rw [show zeroOutside I.n - antichainTail I = steps by omega]
  exact a

/-- No supplied schedule, subtotal, return value or numerical clock.
The full final store and every possible surplus are determined. -/
theorem antichain_entry_halt (I : Input) (h : (Exec.core I).length = 0)
    (fuel spare : ℕ) (word : List Bool) :
    entryView pairedSite I ⟨0,0,0⟩ fuel = (spare, none, slots [] [] [] word) ↔
      antichainInterpolation I.n + antichainTail I + spare = fuel ∧
      word = encodeCount I.n.factorial := by
  have tr := paired_exact I
  rw [← Replay.initial_eq (K := Private), (zero_clocks I h).1, emptyCore_count I h] at tr
  rw [← antichain_entry_header I h, Replay.view_halt_iff tr]
  obtain ⟨steps, price, _⟩ := antichain_visit I h
  refine and_congr ?_ Iff.rfl
  unfold antichainPaired
  omega

end HasseCounting.Stack.SampleSweep.Segment
