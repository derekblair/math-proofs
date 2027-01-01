import URMPostorderGraphRefine
import URMPostorderGraphZeroProbe

/-!
Start from the packet and suffix alone for a fixed instance of the
local rules. Read key zero with a generated padding clock. For the
typed conclusion the initial key must have the all-zero encoding.
The descriptor sweeps and row update still include list computation.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.PacketReply
open Trial Script Width
variable {p w : Nat}

abbrev State := ZeroProbe.State (Pipeline.State (RouteFields.State Routed.Work)) Attend.State

def step {t : Nat} (w : Nat) (best : Keyed.Best) (branch : Keyed.Branch t (key (t+1))) :=
  ZeroProbe.step (Handoff.run Routed.writer
    (Commit.handle (Dispatch.route (Attend.worker w (proposal (t+1)) best branch))))

noncomputable def cells : State → Nat :=
  ZeroProbe.cells (Index.used (Handoff.cost Routed.writer (Commit.bits Attend.cells)))

def field (es : List (Row p w)) := Ruler.width (width es+1) (tree es).nodes w

def time (es : List (Row p w)) (tail : Word) :=
  let b := width es+1
  let j := key b
  let C := (Tape.file (tree es)).length
  let R := field es
  Session.time es tail (Pipeline.time es (Routed.time es))
    (Dispatch.delay j R C (Attend.time j (proposal b) R)) + ZeroProbe.extra b (tree es).nodes w

def peak (es : List (Row p w)) (tail : Word) :=
  let t := width es
  let b := t+1
  let j := key b
  let C := (Tape.file (tree es)).length
  let D := (tree es).nodes
  let R := field es
  let P := Attend.space t j (proposal b) R D C
  let L := Pipeline.space es tail (Routed.space es tail)
  ZeroProbe.peak (Session.peak es tail L (Dispatch.charge t j R D C P)) tail.length b D w

def Returns (es : List (Row p w)) (tail : Word) (best : Keyed.Best)
    (branch : Keyed.Branch (width es) (key (width es+1))) (out : Word) :=
  let z : State := .emit tail.reverse (Readout.finish [] out)
  let g := step w best branch
  out.length = field es+1 ∧
  ∃ n, n ≤ time es tail ∧
    Span g cells (peak es tail) (.play ⟨Setup.input es tail,0,0⟩) n z ∧ g z = none

variable (es : List (Row p w)) (tail : Word)
  {best : Keyed.Best} {branch : Keyed.Branch (width es) (key (width es+1))}

theorem run (lim : Ledger.Limited best branch (field es)) :
    Returns es tail best branch
      (Readout.answer best branch (proposal (width es+1)) (Ruler.query (width es+1))
        (field es) (tree es)) :=
  ZeroProbe.execute Routed.writer es tail (Routed.produces es tail) lim
    (Attend.computes lim w (proposal (width es+1)) (tree es).nodes (Tape.file (tree es)).length)

theorem typed {K V : Type} [DecidableEq K] (initial : K)
    {a : Typed.Algebra K V (width es)} {c : Typed.Codec K V (key (width es+1))}
    (lim : Ledger.Limited best branch (field es))
    (law : Typed.Laws a c best branch (proposal (width es+1)))
    (zero : c.key initial = Ruler.query (width es+1)) :
    Returns es tail best branch
      (Readout.reply (field es) ((Typed.probe initial (Typed.solve a (tree es))).map c.bits)) := by
  have r := run es tail lim
  erw [← zero,Typed.answer law (tree es) initial (field es)] at r
  exact r

end URMBitRun.Graph.PacketReply

#print axioms URMBitRun.Graph.PacketReply.step
#print axioms URMBitRun.Graph.PacketReply.run
#print axioms URMBitRun.Graph.PacketReply.typed
