import URMPostorderGraphRouteFields
import URMPostorderGraphFringeWalk
import URMPostorderGraphLabelFile

/-!
Execute the descriptor traversal on just the endpoint columns and
trimmed addresses. Its two list sweeps are macro transitions. The
space function for these transitions counts boundary data only.
The payload pass and address disposal use individual stack steps.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Routed
open Trial (Word)
open RouteFields (Descriptor Stage)
open LabelFile (lookup)
variable {p w : Nat}

structure Work where
  packet : Release.State
  tape : Trim.File
  width : Nat

def describe (s : Work) : Descriptor :=
  let f := Fringe.walk (lookup s.packet) s.width (s.tape.length+1) ⟨[],[]⟩ s.tape {}
  ⟨f.tags,f.slots,s.width+1⟩

def step : Stage Work → Option (Stage Work)
  | .input r o => some (.work ⟨r,o,Fringe.width (lookup r) o⟩)
  | .work s => some (.done s.packet s.tape (describe s))
  | .done .. => none

def traversal : RouteFields.Pass Work :=
  ⟨step,fun s => Release.cells s.packet+2*s.tape.length+s.width⟩

def reserve (es : List (Row p w)) (tail : Word) :=
  Release.cells (Release.start es tail)+2*(Trim.output es).length+(RouteFields.goal es).size+2

theorem descriptors (es : List (Row p w)) (tail : Word) :
    RouteFields.Builds traversal es tail 2 (reserve es tail) := by
  let r := Release.start es tail
  let o := Trim.output es
  let t := Fringe.width (lookup r) o
  let s : Work := ⟨r,o,t⟩
  have a : describe s = RouteFields.goal es := by
    let project := fun y : Write.Fields × Nat => Descriptor.mk y.1.tags y.1.slots y.2
    change project (Fringe.produce (lookup (Release.start es tail)) o) = _
    rw [LabelFile.lookup_eq]
    exact congrArg project (Fringe.correct es (Trim.ordered es) (Trim.addresses es).1)
  have size : t+1 = (RouteFields.goal es).width := congrArg Descriptor.width a
  refine ⟨2,Nat.le_refl _,.next ?_ (show traversal.step (.input r o) = some (.work s) from rfl)
    (.next ?_ ?_ (.stop (Nat.le_refl _))),rfl⟩
  · simp only [RouteFields.charge,reserve]; omega
  · change Release.cells r+2*o.length+t+2 ≤
      Release.cells r+2*o.length+(RouteFields.goal es).size+2
    unfold Descriptor.size; omega
  · change some (Stage.done r o (describe s) : Stage Work) = _
    rw [a]

def router := RouteFields.router traversal
def time (es : List (Row p w)) := RouteFields.time es 2
def space (es : List (Row p w)) (tail : Word) := RouteFields.space es tail (reserve es tail)

theorem routes (es : List (Row p w)) (tail : Word) :
    Pipeline.Routes router es tail (time es) (space es tail) :=
  RouteFields.routes traversal es tail (descriptors es tail)

def writer := Pipeline.writer router

/-- No supplied planner output or traversal hypothesis. The bound
counts two list sweeps as two calls, not two elementary moves. -/
theorem produces (es : List (Row p w)) (tail : Word) :
    Handoff.Produces writer es tail (Pipeline.time es (time es))
      (Pipeline.space es tail (space es tail)) :=
  Pipeline.produces router es tail (routes es tail)

end URMBitRun.Graph.Routed

#print axioms URMBitRun.Graph.Routed.descriptors
#print axioms URMBitRun.Graph.Routed.routes
#print axioms URMBitRun.Graph.Routed.produces
