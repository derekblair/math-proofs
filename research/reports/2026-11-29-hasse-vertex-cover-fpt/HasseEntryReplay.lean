import HasseEntryJump

/-! Execute the prefix from entry and continue at the last loop.
The intermediate trace starts at the counter and every stack returned
by Replay.run. It ends at the state computed from those stacks. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {L : Type} {P : Program Bus L}

private theorem cancel_front {i j l : Option L} {s t u : Store Bus} {n m : ℕ}
    (front : Trace P i s j t n) (both : Trace P i s l u (m+n)) :
    Trace P j t l u m := by
  induction front with
  | refl => exact both
  | step e _ ih =>
    cases both with
    | step f tail =>
      rw [e] at f
      cases f
      exact ih tail

private theorem front_run (site : Site P pairedInterpolation) (I : Input)
    (h : (Exec.core I).length = 0) (d : Cut) :
    let r := entryFront site I d
    Trace P (some site.beginAt) (Replay.store (callCells I d))
      r.2.1 (Replay.store r.2.2) (entryFrontTicks I.n) := by
  have tr := (Replay.run_trace P (entryFrontTicks I.n) (some site.beginAt) (callCells I d)).2
  have used : (entryFront site I d).1 = 0 := (entry_scale site I h d).1
  rw [entryFront] at used
  rw [used, Nat.sub_zero] at tr
  exact tr

/-- The compressed part alone is a trace of the original program
between the two executable states. No output assumption is needed. -/
theorem entry_middle (site : Site P pairedInterpolation) (I : Input)
    (h : (Exec.core I).length = 0) (d : Cut) (valid : Valid I d) :
    let r := entryFront site I d
    let j := jumpScale I.n r.2.2
    Trace P r.2.1 (Replay.store r.2.2) (some (pairedInterpolation.lastEntry site.addr site.next))
      (Replay.store j.cells) j.ticks := by
  have marks : I.n+49 = (Reader.retained I).length := by
    rw [← Reader.tableNodes_eq, h, Reader.zero_node_count]; rfl
  obtain ⟨_, cells, price⟩ := entry_jump site I h d valid
  have whole := (interpolation_drain I d valid).reach site.placed _ marks.le
  rw [← callCells_eq I d, ← drainCells_eq I d (I.n+49), ← cells, ← price,
    Nat.add_sub_cancel, Nat.add_comm (entryFrontTicks I.n)] at whole
  exact cancel_front (front_run site I h d) whole

def continueEntry (site : Site P pairedInterpolation) (j : EntryJump) (fuel : ℕ) :=
  Replay.view P fuel (some (pairedInterpolation.lastEntry site.addr site.next)) j.cells

/-- Compare control, all stacks and unused fuel for every continuation,
including budgets inside cleanup and beyond the caller's halt. -/
theorem entry_continue (site : Site P pairedInterpolation) (I : Input)
    (h : (Exec.core I).length = 0) (d : Cut) (valid : Valid I d) (fuel : ℕ) :
    let j := jumpScale I.n (entryFront site I d).2.2
    entryView site I d (fuel + (j.ticks + entryFrontTicks I.n)) = continueEntry site j fuel :=
  Replay.view_append ((front_run site I h d).append (entry_middle site I h d valid)) fuel

/-- Share the prefix across adjacent budget probes. -/
structure EntryRun where
  first : ℕ
  last : ℕ
  front : ℕ
  live : Bool
  scaledCells : Replay.Cells Bus
  jump : EntryJump

def EntryRun.used (r : EntryRun) := r.jump.ticks + r.front + r.first

def EntryRun.budget (r : EntryRun) := r.used + (r.jump.marks+1+r.last)

def EntryRun.trial (r : EntryRun) (fuel : ℕ) : Option Schedule :=
  if r.used ≤ fuel then readSchedule fuel (continueEntry pairedSite r.jump (fuel-r.used))
  else none

/-- The search runs only up to the first entry. After the scale builder
there is one arithmetic jump. No total time or coefficient is an input. -/
def runEntry (I : Input) : EntryRun :=
  let last := antichainTail I
  let r := entryFront pairedSite I ⟨0,0,0⟩
  ⟨zeroOutside I.n - last, last, entryFrontTicks I.n, r.1 == 0 && r.2.1.isSome,
    r.2.2, jumpScale I.n r.2.2⟩

theorem entry_trial (I : Input) (h : (Exec.core I).length = 0) (fuel : ℕ) :
    (runEntry I).trial fuel = literal pairedCode I fuel := by
  let d : Cut := ⟨0,0,0⟩
  have mem : d.index ∈ Loop.indices I := by rw [zero_indices I h]; exact List.mem_cons_self
  rw [Loop.indices, List.mem_filter, List.mem_range] at mem
  have valid : Valid I d := mem
  dsimp only [EntryRun.trial, EntryRun.used, runEntry]
  -- split and rw do not find the condition; simp rewrites it in place.
  by_cases enough : (jumpScale I.n (entryFront pairedSite I ⟨0,0,0⟩).2.2).ticks +
      entryFrontTicks I.n + (zeroOutside I.n - antichainTail I) ≤ fuel
  · simp only [enough, ite_true]
    rw [← entry_continue pairedSite I h d valid, ← antichain_entry_header I h,
      Nat.add_assoc, Nat.sub_add_cancel enough, read_header]
  · simp only [enough, ite_false]
    have price := (entry_jump pairedSite I h ⟨0,0,0⟩ valid).2.2
    rw [literalCost_eq (empty_clock I h) valid, zero_interpolation I h, antichain_interpolation]
      at price
    rw [literal_cutoff (paired_exact I), (zero_clocks I h).1, antichainPaired]
    exact (ite_eq_right (by omega : ¬ zeroOutside I.n + antichainInterpolation I.n ≤ fuel)).symm

end HasseCounting.Stack.SampleSweep.Segment
