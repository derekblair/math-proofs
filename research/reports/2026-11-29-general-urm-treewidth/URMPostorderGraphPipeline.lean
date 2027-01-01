import URMPostorderGraphTrimmed
import URMPostorderGraphEdits
import URMPostorderGraphService

/-!
Isolate the missing traversal between two physical passes. It must
use the actual trimmed file, preserve the parked packet and return
the five field stacks and two unary widths. No output frames,
trial clock, table or computed plan are passed to this traversal.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Pipeline
open Trial (Word)
open Handoff (Stage Writer)
variable {σ : Type} {p w U L : Nat}

inductive Job (σ : Type) where
  | input (r : Release.State) (o : Trim.File)
  | work (s : σ)
  | ready (r : Release.State) (f : Write.Fields) (w b : Nat)

structure Router (σ : Type) where
  step : Job σ → Option (Job σ)
  bits : σ → Nat

def bits (a : Router σ) : Job σ → Nat
  | .input r o => Release.cells r + 2*o.length+2
  | .work s => a.bits s+2
  | .ready r f w b => Release.cells r + 3*f.size+w+b+2

def target (es : List (Row p w)) (tail : Word) : Job σ :=
  let y := Edits.prepared (Trim.fetch es (Trim.ordered es))
  .ready (Release.start es tail) y.data y.clock y.width

theorem fields (es : List (Row p w)) (tail : Word) :
    target (σ := σ) es tail =
      .ready (Release.start es tail) (Write.feed (tree es) {}) w (width es+1) := by
  rw [target,Trim.exactTree]
  let q := (URMSeparator.Build.group names es).2.2
  have eq := Edits.routed q [] (fun _ => (0 : Fin (q.width names+1))) {} {}
  exact congrArg (fun f => Job.ready (σ := σ) (Release.start es tail) f w (width es+1)) eq.symm

def Routes (a : Router σ) (es : List (Row p w)) (tail : Word) (U L : Nat) :=
  let r := Release.start es tail
  let last := target (σ := σ) es tail
  ∃ n, n ≤ U ∧ Span a.step (bits a) L (.input r (Trim.output es)) n last ∧
    a.step last = none

inductive State (σ : Type) where
  | trim (r : Release.State) (s : Trim.State)
  | route (j : Job σ)
  | emit (r : Release.State) (s : Write.State)

def cells (a : Router σ) : State σ → Nat
  | .trim r s => Release.cells r + 2*Trim.cells s+2
  | .route j => bits a j+2
  | .emit r s => Release.cells r + 3*Write.cells s+2

def move (a : Router σ) : Stage (State σ) → Option (Stage (State σ))
  | .masks r o => some (.work (.trim r (Trim.start o)))
  | .work (.trim r s) => match Trim.step s with
    | some t => some (.work (.trim r t))
    | none => match s with
      | ⟨.done,[],[],o,false⟩ => some (.work (.route (.input r o)))
      | _ => none
  | .work (.route j) => match a.step j with
    | some k => some (.work (.route k))
    | none => match j with
      | .ready r f w b => some (.work (.emit r ⟨.read,f,w,0,b,[]⟩))
      | _ => none
  | .work (.emit r s) => match Write.step s with
    | some t => some (.work (.emit r t))
    | none => match s.pc with
      | .header => some (.done r s.out)
      | _ => none
  | .done .. => none

def writer (a : Router σ) : Writer (State σ) := ⟨move a,cells a⟩

def budget (es : List (Row p w)) := Write.budget w (width es) (tree es).nodes
def time (es : List (Row p w)) (U : Nat) := Trim.budget es + U + budget es + 4
def space (es : List (Row p w)) (tail : Word) (L : Nat) :=
  Release.cells (Release.start es tail)+2*Trim.space es+L+3*(2*budget es+1)+4

theorem produces (a : Router σ) (es : List (Row p w)) (tail : Word)
    (h : Routes a es tail U L) :
    Handoff.Produces (writer a) es tail (time es U) (space es tail L) := by
  let B := space es tail L
  let r := Release.start es tail
  let used := Handoff.charge (writer a)
  obtain ⟨n,hn,t⟩ := Trim.bounded es
  unfold Routes at h
  rw [fields] at h
  obtain ⟨m,hm,q,stop⟩ := h
  obtain ⟨hw,z⟩ := Write.pass (tree es)
  change Write.time (tree es) ≤ budget es at hw
  have first := t.lift (g := move a) (space := used) (limit := B)
    (fun s => Stage.work (.trim r s))
    (by intro s hs; simp only [used,Handoff.charge,writer,cells,B,space,r]; omega)
    (by intro s u e; simp only [move,e])
  have middle := q.lift (g := move a) (space := used) (limit := B)
    (fun j => Stage.work (.route j))
    (by intro j hj; simp only [used,Handoff.charge,writer,cells,B,space]; omega)
    (by intro j k e; simp only [move,e])
  have last := z.lift (g := move a) (space := used) (limit := B)
    (fun s => Stage.work (.emit r s))
    (by
      intro s hs
      change Write.cells s ≤ 2*budget es+1 at hs
      simp only [used,Handoff.charge,writer,cells,B,space,r]; omega)
    (by intro s u e; simp only [move,e])
  have init : used (.masks r (Owners.output es)) ≤ B := by
    have l := t.bound (.nil _) (Nat.zero_le _)
    simp only [Trim.cells,Trim.start,Trim.size,List.length_nil] at l
    simp only [used,Handoff.charge,B,space,r]; omega
  have endFit : used (.done r (Serial.preorder (tree es))) ≤ B := by
    have l : Write.cells (Write.finish (tree es)) ≤ 2*budget es+1 :=
      z.bound z.run (Nat.le_refl _)
    simp only [Write.cells,Write.finish] at l
    simp only [used,Handoff.charge,B,space,r]; omega
  have emit := last.append (.next (last.bound last.run (Nat.le_refl _))
    rfl (.stop endFit))
  have route := middle.append (.next (middle.bound middle.run (Nat.le_refl _))
    (by simp only [move,stop]; rfl) emit)
  have all := first.append (.next (first.bound first.run (Nat.le_refl _)) rfl route)
  refine ⟨_,?_,.next init rfl all,rfl⟩
  unfold time; omega

end URMBitRun.Graph.Pipeline

#print axioms URMBitRun.Graph.Pipeline.fields
#print axioms URMBitRun.Graph.Pipeline.move
#print axioms URMBitRun.Graph.Pipeline.produces
