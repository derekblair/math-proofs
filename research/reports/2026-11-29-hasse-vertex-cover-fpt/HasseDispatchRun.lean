import HasseDispatchLog
import HasseFlowCheckpoint

/-! The actual sparse interpreter reaches each cut, and its returned
cells can be used as they stand for any further fuel, including a
continuation past the end of the division. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Caller
open Probes Replay
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {i : Option L}
  {v : Cells K} {t : Store K}

private theorem continue_run {j : Option L} {n : ℕ}
    (tr : Trace P i (store v) j t n) :
    let r := run P n i v
    r.1 = 0 ∧ r.2.1 = j ∧ store r.2.2 = t ∧
    ∀ extra, run P (extra+n) i v = run P extra j r.2.2 := by
  have resume (extra : ℕ) :
      run P (extra+n) i v = run P extra j (run P n i v).2.2 := by
    generalize h : store v = s at tr
    induction tr generalizing v with
    | refl => rfl
    | @step a s b u l z m e _ ih =>
      rw [← h, issue_eq] at e
      have pc : (issue (P a) v).1 = b := congrArg Prod.fst e
      have same : store (issue (P a) v).2 = u := congrArg Prod.snd e
      change run P (extra+m) (issue (P a) v).1 (issue (P a) v).2 =
        run P extra l (run P m (issue (P a) v).1 (issue (P a) v).2).2.2
      rw [pc]
      exact ih same
  obtain ⟨w,eq,path⟩ := follow tr v rfl 0
  rw [Nat.zero_add] at path
  exact ⟨congrArg Prod.fst path,congrArg (fun x => x.2.1) path,
    (congrArg (fun x => store x.2.2) path).trans eq,resume⟩

variable (c : Caller P pad i (store v))

theorem live_run {p j : ℕ} (valid : p < 196) (limit : j ≤ hi p-lo p) :
    let r := run P (lo p+j) i v
    r.1 = 0 ∧ r.2.1 = some (c.labelAt p) ∧ store r.2.2 = c.fileAt p j ∧
    ∀ extra, run P (extra+(lo p+j)) i v = run P extra (some (c.labelAt p)) r.2.2 :=
  continue_run (c.at_offset valid limit)

/-- No tail hypothesis is needed to obtain the complete return file.
With the tail, any surplus fuel is returned unused at first halt. -/
theorem live_halt (tail : Trace P (some (c.next ()))
    (c.wire.embed (c.rest 48) (output pad)) none t remaining) (extra : ℕ) :
    view P (extra+haltClock) i v = (extra,none,t) := by
  obtain ⟨w,same,path⟩ := follow (c.halt tail).1 v rfl extra
  unfold view
  simp only [path,run_none,same]

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Caller
