import URMPostorderGraphPending

/-!
Resource accounting at the boundaries of pending jobs. Count both
copies of a junction directory when both children are waiting, plus
their addition lists and all output accumulated so far. The peak is
computed over the trace, not used to run the controller. This is
separate from storage internal to a list operation.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Pending
open RouteFields (Stage)
open Trial (Word)
variable {p w : Nat}

/-- Counted lists, even for zero-bit names. Two bits per file
symbol leave a spare separator. A reversed slot word uses one
bit per symbol preceded by its unary length. -/
def surveySize (p : Nat) (j : Survey) :=
  j.parent.length*(p+1)+2*j.tape.length+3

def taskSize (p : Nat) (j : Task) :=
  (j.book.keys.length+(j.add.getD []).length)*(p+1)+
    2*(j.book.rev.length+j.tape.length)+6

def bits : Work → Nat
  | .scan r o h jobs =>
    Release.cells r+2*o.length+h+(jobs.map (surveySize r.p)).sum+2
  | .emit r o t f jobs =>
    Release.cells r+2*o.length+t+3*f.size+(jobs.map (taskSize r.p)).sum+2

def traversal : RouteFields.Pass Work := ⟨step,bits⟩

def peak : Nat → State → Nat
  | 0,s => RouteFields.charge traversal s
  | n+1,s =>
    match step s with
    | none => RouteFields.charge traversal s
    | some u => max (RouteFields.charge traversal s) (peak n u)

theorem measured {n : Nat} {s z : State} (r : Run step s n z) :
    Span step (RouteFields.charge traversal) (peak n s) s n z := by
  induction r with
  | nil => exact .stop (Nat.le_refl _)
  | next e _ ih =>
    rw [peak,e]
    refine .next (Nat.le_max_left _ _) e ?_
    exact ih.lift id (fun _ h => Nat.le_trans h (Nat.le_max_right _ _)) (fun _ _ h => h)

def reserve (es : List (Row p w)) (tail : Word) :=
  peak (duration es) (.input (Release.start es tail) (Trim.output es))

theorem descriptors (es : List (Row p w)) (tail : Word) :
    RouteFields.Builds traversal es tail (4*es.length+5) (reserve es tail) :=
  ⟨_,budget es,measured (pass es tail).run,rfl⟩

def router := RouteFields.router traversal
def time (es : List (Row p w)) := RouteFields.time es (4*es.length+5)
def space (es : List (Row p w)) (tail : Word) := RouteFields.space es tail (reserve es tail)

theorem routes (es : List (Row p w)) (tail : Word) :
    Pipeline.Routes router es tail (time es) (space es tail) :=
  RouteFields.routes traversal es tail (descriptors es tail)

def writer := Pipeline.writer router

theorem produces (es : List (Row p w)) (tail : Word) :
    Handoff.Produces writer es tail (Pipeline.time es (time es))
      (Pipeline.space es tail (space es tail)) :=
  Pipeline.produces router es tail (routes es tail)

end URMBitRun.Graph.Pending

#print axioms URMBitRun.Graph.Pending.measured
#print axioms URMBitRun.Graph.Pending.descriptors
#print axioms URMBitRun.Graph.Pending.routes
#print axioms URMBitRun.Graph.Pending.produces
