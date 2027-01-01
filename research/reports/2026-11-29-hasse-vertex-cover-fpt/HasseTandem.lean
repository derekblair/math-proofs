import HassePairedGaps

/-! Two executions, one ordered observer. One cursor issues the next
block literally. The other travels across it in groups. They exchange
roles at the cut, including a cut clipped by the first halt. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- A callback on packed instructions and its specification on TM2 edges.
The code-only instance never has to expand the stacks. -/
structure StepObserver (A : Type) where
  visit : A → PairedShot → A
  edge : A → PairedEdge → A
  agree : ∀ a l v, visit a (expose pairedCode l v) = edge a (expose pairedCode l v).edge

variable {A : Type}

def StepObserver.words (f : A → ℕ → A) : StepObserver A where
  visit a x := f a x.code
  edge a e := f a (Replay.Actions.edgeStamp pairedCode e)
  agree a l v := congrArg (f a) (expose_step pairedCode l v).2.2.symm

def StepObserver.configs (f : PairedWatch A) : StepObserver A where
  visit a x := f a x.edge.1 x.edge.2
  edge a e := f a e.1 e.2
  agree _ _ _ := rfl

structure Tandem (I : Input) where
  lead : Checkpoint I
  follow : Checkpoint I
  sync : lead.state.acc.steps = follow.state.acc.steps

namespace Tandem
variable {I : Input}

def start (I : Input) : Tandem I :=
  let p : Checkpoint I := ⟨origin I,aligned_start I⟩
  ⟨p,p,rfl⟩

def time (p : Tandem I) := p.lead.state.acc.steps

/-- Equality at a handoff is about the program counter and every
stack, even if the two compressed files use different layouts. -/
theorem joined (p : Tandem I) :
    cfg p.lead.state.pc (memory p.lead.state.stacks 0) =
      cfg p.follow.state.pc (memory p.follow.state.stacks 0) ∧
    p.lead.state.acc.runs = p.follow.state.acc.runs := by
  refine ⟨Recorder.same_config p.lead.valid p.follow.valid p.sync,?_⟩
  rw [p.lead.valid.counts.runs_prefix,p.follow.valid.counts.runs_prefix,p.sync]

def block (p : Tandem I) (depth n : ℕ) (o : StepObserver A) (a : A) : Tandem I × A :=
  let r := direct pairedCode o.visit n p.lead.state a
  let q := p.follow.seek depth n
  have h := p.lead.valid.direct o.visit o.edge o.agree n a
  let u : Checkpoint I := ⟨r.1,h.1⟩
  have sync : q.state.acc.steps = u.state.acc.steps := by
    change (p.follow.seek depth n).state.acc.steps =
      (direct pairedCode o.visit n p.lead.state a).1.acc.steps
    rw [Checkpoint.seek_time,h.2.1,p.sync,(paired_log I).2]
  (⟨q,u,sync⟩,r.2)

theorem block_spec (p : Tandem I) (depth n : ℕ) (o : StepObserver A) (a : A) :
    let r := p.block depth n o a
    r.1.time = min (p.time+n) (pairedTicks I) ∧
      r.2 = (((pairedLog I).drop p.time).take n).foldl o.edge a := by
  refine ⟨?_,(p.lead.valid.direct o.visit o.edge o.agree n a).2.2⟩
  change (p.follow.seek depth n).state.acc.steps = min (p.lead.state.acc.steps+n) _
  rw [Checkpoint.seek_time,p.sync]

theorem block_words (p : Tandem I) (depth n : ℕ) (f : A → ℕ → A) (a : A) :
    (p.block depth n (.words f) a).2 =
      (((allCodes I).drop p.time).take n).foldl f a := by
  rewrite [(p.block_spec depth n (.words f) a).2,allCodes,codes,← List.map_drop,
    ← List.map_take,List.foldl_map]; rfl

/-- Folding the unread suffix after this block gives exactly the
answer for the old suffix. This also handles a request past halt. -/
theorem block_rest (p : Tandem I) (depth n : ℕ) (o : StepObserver A) (a : A) :
    let r := p.block depth n o a
    ((pairedLog I).drop r.1.time).foldl o.edge r.2 =
      ((pairedLog I).drop p.time).foldl o.edge a := by
  have rest : (pairedLog I).drop (p.block depth n o a).1.time =
      (pairedLog I).drop (p.time+n) := by
    change (pairedLog I).drop (travel pairedCode pairedMatch depth n p.follow.state).acc.steps =
      (pairedLog I).drop (p.lead.state.acc.steps+n)
    rw [p.follow.valid.after_travel pairedMatch depth n,p.sync]
  dsimp only
  rw [rest,(p.block_spec depth n o a).2,← List.drop_drop,← List.foldl_append,
    List.take_append_drop]

end Tandem
end HasseCounting.Stack.SampleSweep.Segment.Witness
