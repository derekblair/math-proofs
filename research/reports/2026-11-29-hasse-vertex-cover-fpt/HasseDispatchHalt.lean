import HasseStepPause
import HasseDispatchEnds
import HasseDispatchFilter
import HasseDispatchReconstruct

/-! A single computation from the empty encoding to the halted
one-bit output. No call, clock, mask or tape certificate is an input. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
open Probes Replay Replay.Actions
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

variable (q : Flow Reg)

theorem grid_exit :
    Trace (program q) (some .header) (store (Replay.initial Private [false]))
      (some (evaluation q).beginAt) (wire.embed seed (gridFile [0])) 758210 :=
  (header q).append (grid_run.trace (call q).left.placed)

theorem records_ready :
    Trace (program q) (some .header) (store (Replay.initial Private [false]))
      (some (evaluation q).next) (wire.embed seed (table [0] pad)) tableClock :=
  delivered (evaluation q) [0] seed (grid_exit q)

theorem finish_table :
    Trace (program q) (some (evaluation q).next) (wire.embed seed (table [0] pad))
      none (slots [] [] [] [true]) reconstructionTicks :=
  (reconstruct.trace (call q).right.right.placed).append (readout q)

theorem empty_trace :
    Trace (program q) (some .header) (store (Replay.initial Private [false]))
      none (slots [] [] [] [true]) haltClock :=
  (records_ready q).append (finish_table q)

/-- The actual sparse run has precisely this first successful budget. -/
theorem budget (fuel : ℕ) :
    Replay.accepts (Replay.run (program q) fuel (some .header) (Replay.initial Private [false])) [true] = true ↔
      haltClock ≤ fuel := by
  rw [replay_iff]
  have tr := empty_trace q
  rw [initial_eq] at tr
  constructor
  · rintro ⟨n,le,path⟩
    exact (tr.halt_length path).le.trans le
  · exact fun le => ⟨_,le,tr⟩

def calls : Caller (program q) pad (some .header) (store (Replay.initial Private [false])) :=
  caller (inside (evaluation q)) [0] pad seed (reach (evaluation q) [0] seed (grid_exit q))

/-- The chronological log of the interpreter, including the last step. -/
def logbook := transcript (program q) (some .header) (Replay.initial Private [false])
  ⟨haltClock,slots [] [] [] [true],empty_trace q⟩

theorem continuous :
    Linked (program q) (cfg (some .header) (slots [false] [] [] []))
      (logbook q) (cfg none (slots [] [] [] [true])) ∧ (logbook q).length = haltClock ∧
    ∀ p < 196, ∀ j < hi p-lo p,
      (logbook q)[lo p+j]? = some ((calls q).point p j,(calls q).point p (j+1)) ∧
      ((logbook q).map (edgeStamp (program q)))[lo p+j]? = some 793 := by
  obtain ⟨links,len⟩ := transcript_spec (empty_trace q)
  refine ⟨?_,len,fun _ hp _ hj => (calls q).edge links hp hj⟩
  rw [← initial_eq]
  exact links

/-- Every observer, including an order-sensitive one, sees the same
successive configurations as iterating the compiled TM2 step. -/
theorem single_steps {A : Type} (f : Watch Bus (Label (body q).Lbl) A) (a : A) :
    let r := walk (program q) f a (some .header) (Replay.initial Private [false])
      ⟨haltClock,slots [] [] [] [true],empty_trace q⟩
    r.2.1 = none ∧ store r.2.2 = slots [] [] [] [true] ∧
      (pulse (program q) f)^[haltClock] (a, some (cfg (some .header) (store (Replay.initial Private [false])))) =
        (r.1, some (cfg none (slots [] [] [] [true]))) :=
  walk_steps (empty_trace q) f a

/-- Pausing at any clock, including halt, preserves the observer and
the sparse cell list exactly. -/
theorem resume {A : Type} (f : Watch Bus (Label (body q).Lbl) A) (a : A)
    (k : ℕ) (le : k ≤ haltClock) :
    let r := Replay.scan (program q) f k a (some .header) (Replay.initial Private [false])
    ∃ h : Stops (program q) r.2.1 r.2.2,
      walk (program q) f a (some .header) (Replay.initial Private [false])
          ⟨haltClock, slots [] [] [] [true], empty_trace q⟩ =
        walk (program q) f r.1 r.2.1 r.2.2 h :=
  walk_pause (empty_trace q) le f a

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
