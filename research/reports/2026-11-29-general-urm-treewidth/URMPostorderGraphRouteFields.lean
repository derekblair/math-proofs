import URMPostorderGraphPipeline
import URMPostorderGraphGathered

/-!
A traversal now owes only the tags, slot words and slot count. Park
these three stacks while reading the masks and scores by address,
then pop every saved address symbol before entering the writer.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.RouteFields
open Trial (Word)
open Trim (File)
open Pipeline (Job Router)
variable {σ : Type} {p w U L : Nat}

structure Descriptor where
  tags : List Write.Tag
  slots : Word
  width : Nat
  deriving DecidableEq, Repr

def Descriptor.size (d : Descriptor) := 3*(d.tags.length+d.slots.length)+d.width

def goal (es : List (Row p w)) : Descriptor :=
  let y := Edits.prepared (Trim.fetch es (Trim.ordered es))
  ⟨y.data.tags,y.data.slots,y.width⟩

inductive Stage (σ : Type) where
  | input (r : Release.State) (o : File)
  | work (s : σ)
  | done (r : Release.State) (o : File) (d : Descriptor)

structure Pass (σ : Type) where
  step : Stage σ → Option (Stage σ)
  bits : σ → Nat

def charge (a : Pass σ) : Stage σ → Nat
  | .input r o => Release.cells r+2*o.length+2
  | .work s => a.bits s+2
  | .done r o d => Release.cells r+2*o.length+d.size+2

def Builds (a : Pass σ) (es : List (Row p w)) (tail : Word) (U L : Nat) :=
  let r := Release.start es tail
  let o := Trim.output es
  let last := Stage.done (σ := σ) r o (goal es)
  ∃ n, n ≤ U ∧ Span a.step (charge a) L (.input r o) n last ∧ a.step last = none

def fill (d : Descriptor) (c : Pick.Fields) : Write.Fields :=
  ⟨d.tags,d.slots,c.required,c.allowed,c.score⟩

inductive State (σ : Type) where
  | plan (s : Stage σ)
  | read (d : Descriptor) (s : Gathered.State)
  | drain (r : Release.State) (o : File) (f : Write.Fields) (w b : Nat)

def cells (a : Pass σ) : State σ → Nat
  | .plan s => charge a s+2
  | .read d s => d.size+3*Gathered.cells s+2
  | .drain r o f w b => Release.cells r+2*o.length+3*f.size+w+b+2

def step (a : Pass σ) : Job (State σ) → Option (Job (State σ))
  | .input r o => some (.work (.plan (.input r o)))
  | .work (.plan s) => match a.step s with
    | some t => some (.work (.plan t))
    | none => match s with
      | .done r o d => some (.work (.read d (Gathered.start r o)))
      | _ => none
  | .work (.read d s) => match Gathered.step s with
    | some t => some (.work (.read d t))
    | none => match s.pick.pc with
      | .done k => some (.work (.drain (Gathered.packetState s) s.pick.tape
          (fill d s.pick.out) k d.width))
      | _ => none
  | .work (.drain r (_::o) f k b) => some (.work (.drain r o f k b))
  | .work (.drain r [] f k b) => some (.ready r f k b)
  | .ready .. => none

def router (a : Pass σ) : Router (State σ) := ⟨step a,cells a⟩
def time (es : List (Row p w)) (U : Nat) :=
  U+Gathered.time es.length w+Gathered.length es.length+4
def space (es : List (Row p w)) (tail : Word) (L : Nat) :=
  L+3*Gathered.space (Release.start es tail)+4

private theorem drain (a : Pass σ) (r : Release.State) (o : File) (f : Write.Fields) (k b : Nat)
    (le : Pipeline.bits (router a) (.work (.drain r o f k b)) ≤ L) :
    Span (step a) (Pipeline.bits (router a)) L (.work (.drain r o f k b)) (o.length+1)
      (.ready r f k b) := by
  induction o with
  | nil =>
    refine .next le rfl (.stop ?_)
    simp only [Pipeline.bits,router,cells,List.length_nil] at *
    omega
  | cons x o ih =>
    refine .next le rfl (ih ?_)
    simp only [Pipeline.bits,router,cells,List.length_cons] at *
    omega

theorem joined (es : List (Row p w)) (tail : Word) :
    Pipeline.target (σ := σ) es tail =
      .ready (Release.start es tail) (fill (goal es) (Pick.take (Gathered.result es)))
        w (goal es).width := rfl

private theorem fits (a : Pass σ) (r : Release.State) (o : File) (d : Descriptor) (c : Columns) :
    Pipeline.bits (router a)
      (.work (.drain r o (fill d (Pick.take c)) r.w d.width)) ≤
    Pipeline.bits (router a) (.work (.read d (Gathered.finish r o c))) := by
  simp only [Pipeline.bits,router,cells,fill,Descriptor.size,Write.Fields.size,
    Gathered.cells,Gathered.finish,Gathered.park,Pick.finish,Pick.cells,Pick.extra,
    Pick.take,Pick.Fields.size,Release.cells,Columns.bits,List.length_nil]
  omega

theorem routes (a : Pass σ) (es : List (Row p w)) (tail : Word) (h : Builds a es tail U L) :
    Pipeline.Routes (router a) es tail (time es U) (space es tail L) := by
  let B := space es tail L
  let used := Pipeline.bits (router a)
  let r := Release.start es tail
  let o := Trim.output es
  let d := goal es
  let c := Gathered.result es
  obtain ⟨n,hn,q,stop⟩ := h
  obtain ⟨t,_⟩ := Gathered.pass es tail
  have descriptors : d.size ≤ L := by
    have fit := q.bound q.run (Nat.le_refl _)
    change Release.cells r+2*o.length+d.size+2 ≤ L at fit
    omega
  have first := q.lift (g := step a) (space := used) (limit := B)
    (fun s => Job.work (.plan s))
    (by intro s hs; simp only [used,Pipeline.bits,router,cells,B,space]; omega)
    (by intro s u e; simp only [step,e])
  have second := t.lift (g := step a) (space := used) (limit := B)
    (fun s => Job.work (.read d s))
    (by intro s hs; simp only [used,Pipeline.bits,router,cells,B,space]; omega)
    (by intro s u e; simp only [step,e])
  have ok := second.bound second.run (Nat.le_refl _)
  have third := drain a r o (fill d (Pick.take c)) r.w d.width
    (Nat.le_trans (fits a r o d c) ok)
  have last := second.append (.next ok rfl third)
  have all := first.append (.next (first.bound first.run (Nat.le_refl _))
    (by simp only [step,stop]; rfl) last)
  have init : used (.input r o) ≤ B := by
    have le : Release.cells r+2*o.length+2 ≤ L := q.bound (.nil _) (Nat.zero_le _)
    change Release.cells r+2*o.length+2 ≤ B
    unfold B space; omega
  unfold Pipeline.Routes
  rw [joined]
  refine ⟨_,?_,.next init rfl all,rfl⟩
  unfold time o
  rw [(Gathered.prices es).1]
  omega

end URMBitRun.Graph.RouteFields

#print axioms URMBitRun.Graph.RouteFields.step
#print axioms URMBitRun.Graph.RouteFields.joined
#print axioms URMBitRun.Graph.RouteFields.routes
