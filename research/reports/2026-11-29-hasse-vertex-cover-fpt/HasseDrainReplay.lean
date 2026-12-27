import HasseRecordClock
import HasseResumeHalt

/-! A literal suffix of interpolation. Serialize a state reached before
the last cleanup test, then give the original program the remaining
fuel. No duration or expected output is used by the suffix itself. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem group_drain {p q u : Flow Bus} {s t v : Store Bus} {a b k : ℕ}
    (front : Runs (.seq p q) s t a) (back : FinalDrain (lag .kn) k u t v b) :
    FinalDrain (lag .kn) k (.seq p (.seq q u)) s v (a+b) := by
  cases front with
  | seq left right => exact ((back.prepend right).prepend left).congr rfl (Nat.add_assoc ..).symm

/-- The cost used for the checkpoint is the duration of the original
call. The two prefixes agree by determinism through the private halt. -/
theorem interpolation_drain (I : Input) (d : Cut) (valid : Valid I d) :
    FinalDrain (lag .kn) (Reader.retained I).length pairedInterpolation
      (before I d) (afterCall I d) (literalCost I d) := by
  obtain ⟨_, _, front, back⟩ := record_drain I d valid
  have whole := group_drain (p := Layout.gridOf layout) (q := mounted prepare pairedSample)
    (u := reconstruct) front back
  have placed : Placed (Replay.standalone pairedInterpolation) pairedInterpolation some none :=
    fun _ => rfl
  have stop : Trace (Replay.standalone pairedInterpolation) (some none)
      (afterCall I d) none (afterCall I d) 1 := .step rfl .refl
  have same := ((whole.run.trace placed).append stop).halt_length
    (((literalCost_clock I d valid).trace placed).append stop)
  exact whole.congr rfl (Nat.add_left_cancel same)

/-- Only the remaining unary marks are allocated. The accumulator,
census, tuple, input ports and output word all belong to this call. -/
def drainCells (I : Input) (d : Cut) (r : ℕ) : Replay.Cells Bus :=
  Replay.write (lag .kn) (unary r)
    (Replay.write (.work .out) (resultWord I d) (callCells I d))

theorem drainCells_eq (I : Input) (d : Cut) (r : ℕ) :
    Replay.store (drainCells I d r) = Function.update (afterCall I d) (lag .kn) (unary r) := by
  rw [drainCells, Replay.store_write, Replay.store_write, callCells_eq, afterCall]

variable {L : Type} {P : Program Bus L}

/-- All steps here, including the empty test and any subsequent halt,
use the compiled code of P. -/
def drainView (site : Site P pairedInterpolation) (I : Input) (d : Cut) (r fuel : ℕ) :=
  Replay.view P fuel (some (pairedInterpolation.lastEntry site.addr site.next)) (drainCells I d r)

/-- Equality at *every* continuation budget, including zero, preserves
the program counter, unused fuel and the entire store. -/
theorem drain_view (site : Site P pairedInterpolation) (I : Input) (d : Cut)
    (valid : Valid I d) {r : ℕ} (hr : r ≤ (Reader.retained I).length) (fuel : ℕ) :
    Replay.view P (fuel + (literalCost I d - (r+1))) (some site.beginAt) (callCells I d) =
      drainView site I d r fuel := by
  have tr := (interpolation_drain I d valid).reach site.placed r hr
  rw [← callCells_eq I d, ← drainCells_eq I d r] at tr
  exact Replay.view_append tr fuel

def privateSite : Site (Replay.standalone pairedInterpolation) pairedInterpolation where
  addr := some
  next := none
  read := id
  read_eq _ _ := Iff.rfl
  placed _ := rfl

/-- Accelerate a trial with a known duration. Charge the prefix, run
the remaining code and discount the private halt exactly once. -/
def drainTrial (I : Input) (d : Cut) (ticks r fuel : ℕ) : Option (ℕ × Store Bus) :=
  let skip := ticks - (r+1)
  if skip ≤ fuel then
    let v := drainView privateSite I d r (fuel+1-skip)
    if v.2.1.isNone then some (fuel-v.1, v.2.2) else none
  else none

theorem drain_trial (I : Input) (d : Cut) (valid : Valid I d) {ticks r : ℕ}
    (cost : literalCost I d = ticks) (hr : r ≤ (Reader.retained I).length) (fuel : ℕ) :
    drainTrial I d ticks r fuel = Replay.flowTrial pairedInterpolation (callCells I d) fuel := by
  subst ticks
  dsimp only [drainTrial]
  split
  · rename_i enough
    rw [← drain_view privateSite I d valid hr,
      Nat.sub_add_cancel (le_trans enough (Nat.le_succ fuel))] <;> rfl
  · rename_i short
    rw [Replay.flowTrial_cutoff (literalCost_clock I d valid) (callCells_eq I d),
      ite_eq_right (by omega : ¬ literalCost I d ≤ fuel)]

/-- The two adjacent observations separate the return from the private
halt. In particular the last test belongs to interpolation. -/
theorem private_boundary (I : Input) (d : Cut) (valid : Valid I d)
    {r : ℕ} (hr : r ≤ (Reader.retained I).length) (spare : ℕ) :
    drainView privateSite I d r (r+1) = (0, some none, afterCall I d) ∧
    drainView privateSite I d r (spare + (r+2)) = (spare, none, afterCall I d) := by
  have bound := (interpolation_drain I d valid).bound
  have trace : Trace (Replay.standalone pairedInterpolation) (some privateSite.beginAt)
      (before I d) (some privateSite.next) (afterCall I d) (literalCost I d) :=
    (literalCost_clock I d valid).trace privateSite.placed
  have out : Replay.store (Replay.write (.work .out) (resultWord I d) (callCells I d)) =
      afterCall I d := by rw [Replay.store_write, callCells_eq, afterCall]
  rw [← callCells_eq I d, ← out] at trace
  rw [← drain_view privateSite I d valid hr, ← drain_view privateSite I d valid hr,
    show r+1+(literalCost I d-(r+1)) = 0+literalCost I d by omega,
    show spare+(r+2)+(literalCost I d-(r+1)) = spare+1+literalCost I d by omega,
    Replay.view_append trace, Replay.view_append trace]
  change (0, some (none : Option pairedInterpolation.Lbl),
      Replay.store (Replay.write (.work .out) (resultWord I d) (callCells I d))) =
      (0, some none, afterCall I d) ∧
    Replay.view (Replay.standalone pairedInterpolation) spare none
      (Replay.write (.work .out) (resultWord I d) (callCells I d)) = _
  unfold Replay.view
  rw [Replay.run_none]
  exact ⟨congrArg (fun s => (0, some (none : Option pairedInterpolation.Lbl), s)) out,
    congrArg (fun s => (spare, (none : Option (Option pairedInterpolation.Lbl)), s)) out⟩

end HasseCounting.Stack.SampleSweep.Segment
