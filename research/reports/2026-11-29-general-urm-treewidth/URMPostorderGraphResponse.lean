import URMPostorderGraphOperate
import URMPostorderGraphOrdinal

/-!
Packet-to-reply simulation with the same interpreter on every input.
Only proposal evaluation and competition are parameters of the service.
The two descriptor traversals in the writer still use list operations.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Response
open Trial Width Script
variable {p w : Nat}

abbrev Front := Pipeline.State (RouteFields.State Routed.Work)
abbrev State := ZeroProbe.State Front Uniform.State

def core (best : Keyed.Best) (g : Uniform.Rule) :=
  Handoff.run Routed.writer (Commit.handle (Dispatch.route (Uniform.worker best g)))

def step (best : Keyed.Best) (g : Uniform.Rule) := ZeroProbe.step (core best g)

noncomputable def charge :=
  Index.used (Handoff.cost Routed.writer (Commit.bits Uniform.cells))

noncomputable def cells : State → Nat := ZeroProbe.cells charge

def time (es : List (Row p w)) (tail : Word) (R : Nat) :=
  let b := width es+1
  let C := (Tape.file (tree es)).length
  Session.time es tail (Pipeline.time es (Routed.time es))
    (Dispatch.delay (key b) R C (Uniform.time b R C))

def peak (es : List (Row p w)) (tail : Word) (R : Nat) :=
  let t := width es
  let C := (Tape.file (tree es)).length
  let D := (tree es).nodes
  Session.peak es tail (Pipeline.space es tail (Routed.space es tail))
    (Dispatch.charge t (key (t+1)) R D C (Uniform.space t R D C))

def Returns (es : List (Row p w)) (tail : Word) (best : Keyed.Best)
    (g : Uniform.Rule) (out : Word) :=
  let z : State := .emit tail.reverse (Readout.finish [] out)
  let b := width es+1
  let D := (tree es).nodes
  let R := PacketReply.field es
  out.length = R+1 ∧
  ∃ n, n ≤ time es tail R + ZeroProbe.extra b D w ∧
    Span (step best g) cells (ZeroProbe.peak (peak es tail R) tail.length b D w)
      (.play ⟨Setup.input es tail,0,0⟩) n z ∧ step best g z = none

variable (es : List (Row p w)) (tail : Word) {best : Keyed.Best} {g : Uniform.Rule}
  {branch : Keyed.Branch (width es) (key (width es+1))}

theorem run (lim : Ledger.Limited best branch (PacketReply.field es))
    (ok : Uniform.Implements g branch) :
    Returns es tail best g
      (Readout.answer best branch (proposal (width es+1)) (Ruler.query (width es+1))
        (PacketReply.field es) (tree es)) :=
  ZeroProbe.execute Routed.writer es tail (Routed.produces es tail) lim
    (Uniform.computes lim ok w (tree es).nodes (Tape.file (tree es)).length)

theorem typed {K V : Type} [DecidableEq K] (initial : K)
    {a : Typed.Algebra K V (width es)} {c : Typed.Codec K V (key (width es+1))}
    (lim : Ledger.Limited best branch (PacketReply.field es))
    (ok : Uniform.Implements g branch)
    (law : Typed.Laws a c best branch (proposal (width es+1)))
    (zero : c.key initial = Ruler.query (width es+1)) :
    Returns es tail best g (Readout.reply (PacketReply.field es)
      ((Typed.probe initial (Typed.solve a (tree es))).map c.bits)) := by
  have r := run es tail lim ok
  erw [← zero,Typed.answer law (tree es) initial (PacketReply.field es)] at r
  exact r

end URMBitRun.Graph.Response

#print axioms URMBitRun.Graph.Response.step
#print axioms URMBitRun.Graph.Response.run
#print axioms URMBitRun.Graph.Response.typed
