import MathProofs.HasseJump.CountWrites

/-! # From postorder to a list of independent instruction blocks

The stack holds each pending subtree's last sheet and the length of the
program before that sheet. A join consumes right then left. The log
stores a copy of each new frame and the two consumed frames, with
constant dummy fields at a leaf. All instructions can then be emitted
by one flat map.
-/

namespace HasseJump.CountProgram.Targets
open Guarded
open Binary (Word Rows)

abbrev Frame := ℕ × Sheet
abbrev Action := Frame × Frame × Frame
abbrev Journal := ℕ × List Frame × List Action

def dummy : Frame := (0,false,[],[],[])

def record (q : Journal) (t : Sheet) : Journal :=
  let a := (q.1,t)
  let z := q.2.1
  let m := q.1 + 2*t.2.2.2.length
  bif t.1 then (m,a :: z,(a,dummy,dummy) :: q.2.2) else
    (m,a :: z.tail.tail,(a,z.getD 1 dummy,z.getD 0 dummy) :: q.2.2)

def named (a : Frame) := labelRows a.1 a.2.2.2.2

def instruction (n : ℕ) (w : Weights) (u : Action) (x : Key) : RowLine :=
  let t := u.1.2
  let l := u.2.1
  let r := u.2.2
  bif t.1 then leafLine n w t.2.1 t.2.2.1 x else
    joinLine t.2.2.1 l.2.2.2.1 r.2.2.2.1 (named l) (named r) x

def block (n : ℕ) (w : Weights) (u : Action) : Program :=
  writes u.1.1 u.1.2.2.2.2 (instruction n w u)

def output (n : ℕ) (w : Weights) (q : Journal) : Program :=
  q.2.2.reverse.flatMap (block n w)

def emitAll (n : ℕ) (w : Weights) (l : List Sheet) : Program :=
  output n w (l.foldl record (0,[],[]))

def compile (n : ℕ) (w : Weights) (c : Catalog) : Template :=
  complete n c (emitAll n w c.2.2)

def template (p : HasseTreedepth.Param.Poset) (w : Weights) : Template :=
  compile p.code.N w (generate p w)

end HasseJump.CountProgram.Targets
