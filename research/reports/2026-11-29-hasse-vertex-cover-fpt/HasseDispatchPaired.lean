import HasseStepIndex
import HasseDispatchHalt
import HasseInterpolationSite
import HasseStepMeter

/-! Specialize the unconditional empty trace to the original paired
machine. Both the program and its call site are definitionally equal.
The body of the nonempty branch includes the initial census packing. -/
namespace HasseCounting.Stack.SampleSweep.EmptyPaired
open Segment.Witness.DivisionGaps Segment.Witness.DivisionGaps.Dispatch
open Replay
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def nonemptyBranch : Flow Reg :=
  .seq packCensus (.seq initSlots (.seq rootCount
    (.seq (withActive (routed pairedRecursive)) releaseRoot)))

theorem code_eq : Sweep.program nonemptyBranch = pairedCode := rfl

theorem placement : Sweep.call nonemptyBranch = pairedSite := rfl

theorem grid_exit :
    Trace pairedCode (some .header) (slots [false] [] [] [])
      (some pairedSite.right.left.beginAt)
      (wire.embed Sweep.seed (Sweep.gridFile [0])) 758210 := by
  have tr := Sweep.grid_exit nonemptyBranch
  rw [initial_eq] at tr
  exact tr

theorem tail :
    Trace pairedCode (some pairedSite.right.right.beginAt)
      (wire.embed Sweep.seed (Sweep.table [0] pad))
      none (slots [] [] [] [true]) Sweep.reconstructionTicks :=
  Sweep.finish_table nonemptyBranch

theorem trace :
    Trace pairedCode (some .header) (slots [false] [] [] [])
      none (slots [] [] [] [true]) haltClock := by
  have tr := Sweep.empty_trace nonemptyBranch
  rw [initial_eq] at tr
  exact tr

theorem output :
    Nonempty (Turing.TM2OutputsInTime pairedMachine.tm [false] (some [true]) haltClock) :=
  Trace.outputs trace le_rfl

theorem threshold (fuel : ℕ) :
    Replay.accepts (Replay.run pairedCode fuel (some .header)
      (Replay.initial Private [false])) [true] = true ↔ haltClock ≤ fuel :=
  Sweep.budget nonemptyBranch fuel

/-- A single run of the unbounded observer counts the steps. Its
stopping test only reads the program counter. -/
theorem execution {A : Type} (f : Watch Bus (Label pairedBody.Lbl) A) (a : A) :
    let r := walk pairedCode (meter f) (0, a) (some .header) (Replay.initial Private [false])
      ⟨haltClock,slots [] [] [] [true],Sweep.empty_trace nonemptyBranch⟩
    r.1.1 = haltClock ∧ r.2.1 = none ∧ store r.2.2 = slots [] [] [] [true] ∧
      (pulse pairedCode f)^[haltClock]
        (a, some (cfg (some .header) (store (Replay.initial Private [false])))) =
          (r.1.2, some (cfg none (slots [] [] [] [true]))) :=
  metered_steps (Sweep.empty_trace nonemptyBranch) f a

/-- A live configuration has a unique clock, even if the observer
forgets every transition and the requested fuel exceeds the halt time. -/
private theorem unique_clock {K L A : Type} [DecidableEq K]
    {P : Program K L} {i : Option L} {v : Cells K} {t u : Store K}
    {n m : ℕ} {j : L} (tr : Trace P i (store v) none t n)
    (visit : Trace P i (store v) (some j) u m)
    (f : Watch K L A) (a : A) (k : ℕ) :
    asConfig (Replay.scan P f k a i v) = cfg (some j) u ↔ k = m := by
  have linked := (transcript_spec tr).1
  obtain ⟨_,hit,_⟩ := linked.at_trace visit (by simp)
  have before := List.getElem?_eq_some_iff.mp hit
  have hm : m ≤ n := by
    rw [← (transcript_spec tr).2]
    exact before.choose.le
  have at_m : asConfig (Replay.scan P f m a i v) = cfg (some j) u :=
    Option.some.inj ((scan_cut tr hm f a).1.steps.symm.trans visit.steps)
  constructor
  · intro eq
    by_cases le : k ≤ n
    · exact scan_injective tr le hm f a (eq.trans at_m.symm)
    · have dead := (walk_steps tr f a).1
      rw [← (scan_finished tr k f a).mpr (by omega)] at dead
      have bad : (none : Option L) = some j := dead.symm.trans (congrArg (fun c => c.l) eq)
      cases bad
  · rintro rfl
    exact at_m

open Segment.Witness.DivisionGaps.Probes

/-- This is an equivalence about the compiled paired program. The
endpoint after the last interior edge is included as well. -/
theorem probe_iff {A : Type} (f : Watch Bus (Label pairedBody.Lbl) A) (a : A)
    {p j : ℕ} (valid : p < 196) (limit : j ≤ hi p-lo p) (k : ℕ) :
    asConfig (Replay.scan pairedCode f k a (some .header) (Replay.initial Private [false])) =
      (Sweep.calls nonemptyBranch).point p j ↔ k = lo p+j :=
  unique_clock (Sweep.empty_trace nonemptyBranch)
    ((Sweep.calls nonemptyBranch).at_offset valid limit) f a k

theorem continuous :
    Linked pairedCode (cfg (some .header) (slots [false] [] [] []))
      (Sweep.logbook nonemptyBranch) (cfg none (slots [] [] [] [true])) ∧
    (Sweep.logbook nonemptyBranch).length = haltClock ∧
    ∀ p < 196, ∀ j < hi p-lo p,
      (Sweep.logbook nonemptyBranch)[lo p+j]? =
        some ((Sweep.calls nonemptyBranch).point p j, (Sweep.calls nonemptyBranch).point p (j+1)) ∧
      ((Sweep.logbook nonemptyBranch).map (Replay.Actions.edgeStamp pairedCode))[lo p+j]? =
        some 793 :=
  Sweep.continuous nonemptyBranch

end HasseCounting.Stack.SampleSweep.EmptyPaired
