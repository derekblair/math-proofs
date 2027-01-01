import HassePairedRun
import HasseStackReplay

/-! Registers and arithmetic at the recursive entry, shared with the
short executable regressions. The word width includes its sign bit. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open Reg

def rootFlow : Flow Reg := withActive (routed pairedRecursive)

def loadRoot (h W : ℕ) (xs : List ℕ) (s : Replay.Cells Reg) :=
  let M := 2*h+2
  let s := Replay.write (work 0) (targetWords W xs) s
  let s := Replay.write (work 4) (ulist (List.ofFn (fun _ : Fin M => 1))) s
  let s := Replay.write (work 5) [] s
  let s := Replay.write (work 6) [] s
  let s := Replay.write (work 7) [] s
  let s := Replay.write (work 8) [] s
  let s := Replay.write (work 9) [] s
  let s := Replay.write (work 10) (unary M) s
  Replay.write (work 11) (unary (types h - 1)) s

/-- A root entry independent of the mask, earlier answers and pending nodes.
The width argument lets small simulations exercise exactly this packing. -/
def isolatedCells (h n W : ℕ) (xs : List ℕ) (t : ℕ) :=
  loadRoot h W xs [(point, unary t), (z, enc W t), (pw, unary W),
    (size, unary n), (core, unary h), (counts, ulist xs)]

/-- All point-specific setup and cleanup costs equal this term plus t. -/
def rootCharge (h n W : ℕ) :=
  (9*n + 10*types h)*W + 20*n + 27*types h + 20*h + 36

end HasseCounting.Stack.SampleSweep.Segment
