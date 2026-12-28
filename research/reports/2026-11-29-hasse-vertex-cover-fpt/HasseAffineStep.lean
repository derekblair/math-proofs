import HasseAffineSuffix
import HasseFrontWrite

/-! A direct observation retains the label, both compressed files
and the addressed actions in execution order. Only the specification
expands a file into Boolean lists. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type}

structure Shot (K L : Type) where
  label : L
  source : File K
  result : Exit K L

def Shot.code (x : Shot K L) : ℕ := word x.result.2.2

def Shot.commit (x : Shot K L) (a : Tally) : State K L Tally :=
  deposit a (x.result.1,x.result.2.1,⟨[(Span.one,x.code)],1⟩)

variable [DecidableEq K] {P : Program K L} {es : List (Edge K L)} {t : Store K}

def Shot.edge (x : Shot K L) : Edge K L :=
  (cfg (some x.label) (memory x.source 0), cfg x.result.1 (memory x.result.2.1 0))

def expose (P : Program K L) (l : L) (v : File K) : Shot K L :=
  ⟨l,v,compiledWrite P l v⟩

theorem expose_step (P : Program K L) (l : L) (v : File K) :
    let x := expose P l v
    Turing.TM2.step (fun i => compile (P i)) x.edge.1 = some x.edge.2 ∧
    Actions.actions (P l) x.edge.1.stk = x.result.2.2 ∧
    Actions.edgeStamp P x.edge = x.code := by
  have h := compiledWrite_effect P l v
  refine ⟨?_,h.2,?_⟩
  · change some (Turing.TM2.stepAux (compile (P l)) none (memory v 0)) =
      some (expose P l v).edge.2
    rw [compile_exact,h.1] <;> rfl
  · change Actions.stamp (P l) (memory v 0) = _
    rw [Actions.stamp,h.2] <;> rfl

omit [DecidableEq K] in
theorem Shot.time (x : Shot K L) (a : Tally) :
    (x.commit a).acc.steps = a.steps + 1 := by
  rw [Shot.commit,deposit_time,← Tile.length] <;> rfl

/-- Consume exactly the next edge, including an edge to halt. -/
theorem OnLog.expose {l : L} {v : File K} {a : Tally}
    (h : OnLog P es t ⟨some l,v,a⟩) :
    let x := Batch.expose P l v
    OnLog P es t (x.commit a) ∧ es.drop a.steps = x.edge :: es.drop (x.commit a).acc.steps := by
  let x := Batch.expose P l v
  have next : OnLog P es t (x.commit a) :=
    h.deposit (r := (x.result.1,x.result.2.1,⟨[(Span.one,x.code)],1⟩))
      (follows_one (compiledWrite_effect P l v))
  refine ⟨next,?_⟩
  have links : Linked P (cfg (some l) (memory v 0)) (es.drop a.steps) (cfg none t) :=
    h.remaining
  change es.drop a.steps = x.edge :: es.drop (x.commit a).acc.steps
  rw [Shot.time,← List.drop_drop]
  cases cut : es.drop a.steps with
  | nil =>
    rw [cut,Linked] at links
    cases links
  | cons e rest =>
    rw [cut] at links
    have same : e = x.edge := Prod.ext links.1
      (Option.some.inj (links.2.1.symm.trans (expose_step P l v).1))
    rw [same] <;> rfl

end HasseCounting.Stack.Replay.Batch
