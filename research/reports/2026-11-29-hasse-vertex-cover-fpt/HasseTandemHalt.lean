import HasseTandem

/-! Stream complementary blocks until the original program halts.
The block size may change in response to observations. No schedule,
preliminary run or stored segment of the action log is needed. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {A : Type}

private theorem fewer (p : Tandem I) (depth w : ℕ) (o : StepObserver A) (a : A)
    (live : ¬ p.lead.state.pc.isNone = true) :
    pairedTicks I - (p.block depth (w+1) o a).1.time < pairedTicks I - p.time := by
  have lt : p.time < pairedTicks I := by
    rw [time,← (paired_log I).2]
    apply lt_of_le_of_ne p.lead.valid.le
    intro eq
    exact live (by rewrite [p.lead.valid.halt_iff.mpr eq]; rfl)
  rw [(p.block_spec depth (w+1) o a).1]
  omega

/-- The policy chooses the number of *additional* instructions.
A live block always issues at least one. -/
def finish (p : Tandem I) (depth : ℕ) (width : A → ℕ) (o : StepObserver A) (a : A) :
    Tandem I × A :=
  if h : p.lead.state.pc.isNone then (p,a)
  else
    let r := p.block depth (width a+1) o a
    finish r.1 depth width o r.2
termination_by pairedTicks I - p.time
decreasing_by exact fewer p depth (width a) o a h

theorem finish_spec (p : Tandem I) (depth : ℕ) (width : A → ℕ) (o : StepObserver A) (a : A) :
    let r := p.finish depth width o a
    r.1.time = pairedTicks I ∧ r.2 = ((pairedLog I).drop p.time).foldl o.edge a := by
  rw [finish]
  split
  · rename_i done
    have halt : p.lead.state.pc = none := by
      cases e : p.lead.state.pc with
      | none => rfl
      | some _ => rw [e] at done; cases done
    have last : p.time = (pairedLog I).length := p.lead.valid.halt_iff.mp halt
    refine ⟨last.trans (paired_log I).2,?_⟩
    rewrite [last,List.drop_eq_nil_of_le le_rfl]; rfl
  · rename_i live
    let r := p.block depth (width a+1) o a
    have step := finish_spec r.1 depth width o r.2
    exact ⟨step.1,step.2.trans (p.block_rest depth (width a+1) o a)⟩
termination_by pairedTicks I - p.time
decreasing_by exact fewer p depth (width a) o a (by assumption)

/-- Both cursors have reached the same first halt with the correct
output. This applies at the header or after any sequence of handoffs. -/
theorem finish_output (p : Tandem I) (depth : ℕ) (width : A → ℕ) (o : StepObserver A) (a : A) :
    let q := (p.finish depth width o a).1
    q.lead.state.pc = none ∧ q.follow.state.pc = none ∧
      memory q.lead.state.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      memory q.follow.state.stacks 0 = slots [] [] [] (encodeCount (count I)) := by
  let q := (p.finish depth width o a).1
  have stop : q.lead.state.acc.steps = (pairedLog I).length :=
    (p.finish_spec depth width o a).1.trans (paired_log I).2.symm
  have l := q.lead.valid.halt_iff.mpr stop
  have r := q.follow.valid.halt_iff.mpr (q.sync.symm.trans stop)
  exact ⟨l,r,(q.lead.valid.counts.done l).1,(q.follow.valid.counts.done r).1⟩

theorem finish_words (p : Tandem I) (depth : ℕ) (width : A → ℕ)
    (f : A → ℕ → A) (a : A) :
    (p.finish depth width (.words f) a).2 = ((allCodes I).drop p.time).foldl f a := by
  rewrite [(p.finish_spec depth width (.words f) a).2,allCodes,codes,← List.map_drop,
    List.foldl_map]; rfl

/-- A single accumulator preserves the interleaving, even for an
observer depending on the order and both configurations of every step. -/
theorem complete (I : Input) (depth : ℕ) (width : A → ℕ) (f : PairedWatch A) (a : A) :
    let r := (start I).finish depth width (.configs f) a
    r.1.time = pairedTicks I ∧ r.2 = (walkPaired I f a).1.2 := by
  obtain ⟨last,out⟩ := (start I).finish_spec depth width (.configs f) a
  rw [show (start I).time = 0 from rfl,List.drop_zero] at out
  exact ⟨last,out.trans (paired_log_fold I f a)⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
