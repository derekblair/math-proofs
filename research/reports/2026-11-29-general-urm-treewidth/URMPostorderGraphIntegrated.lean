import URMPostorderGraphRouted
import URMPostorderGraphAttended
import URMPostorderGraphRespond

/-!
Compose the executable writer, operand gate, offer handler and root
probe. The width parameters of the local rules and the query refer
to the grouping computed from this packet. Only the fixed payload
laws remain as assumptions on these functions. These are mixed
transition counts. Descriptor sweeps and local updates are macros.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Integrated
open Trial Script Width
variable {p w R : Nat}

abbrev State := Respond.State (Pipeline.State (RouteFields.State Routed.Work)) Attend.State

def move {t : Nat} (w : Nat) (best : Keyed.Best) (branch : Keyed.Branch t (key (t+1))) :=
  Respond.step (Handoff.run Routed.writer
    (Commit.handle (Dispatch.route (Attend.worker w (proposal (t+1)) best branch))))

noncomputable def cells : State → Nat :=
  Respond.cells (Index.used (Handoff.cost Routed.writer (Commit.bits Attend.cells)))

def time (es : List (Row p w)) (tail : Word) (R : Nat) :=
  let b := width es+1
  let j := key b
  let C := (Tape.file (tree es)).length
  Session.time es tail (Pipeline.time es (Routed.time es))
    (Dispatch.delay j R C (Attend.time j (proposal b) R)) + Respond.extra b (total b) j R

def peak (es : List (Row p w)) (tail : Word) (R : Nat) :=
  let t := width es
  let b := t+1
  let j := key b
  let C := (Tape.file (tree es)).length
  let D := (tree es).nodes
  let P := Attend.space t j (proposal b) R D C
  let L := Pipeline.space es tail (Routed.space es tail)
  Respond.peak (Session.peak es tail L (Dispatch.charge t j R D C P))
    tail.length b (total b) j R

theorem run (es : List (Row p w)) (tail : Word) (q : BitVec (key (width es+1)))
    {best : Keyed.Best} {branch : Keyed.Branch (width es) (key (width es+1))}
    (lim : Ledger.Limited best branch R) :
    let reply := Readout.answer best branch (proposal (width es+1)) q R (tree es)
    let z : State := .probe tail.reverse (Readout.finish [] reply)
    let g := move w best branch
    reply.length = R+1 ∧
    ∃ n, n ≤ time es tail R ∧
      Span g cells (peak es tail R) (.play (Setup.input es tail) (word q) R) n z ∧
      g z = none :=
  Respond.execute Routed.writer es tail q (Routed.produces es tail) lim
    (Attend.computes lim w (proposal (width es+1)) (tree es).nodes (Tape.file (tree es)).length)

end URMBitRun.Graph.Integrated

#print axioms URMBitRun.Graph.Integrated.move
#print axioms URMBitRun.Graph.Integrated.run
