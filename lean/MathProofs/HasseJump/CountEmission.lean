import MathProofs.HasseJump.CountWrites

/-! # From postorder to a list of independent instruction blocks

The stack holds each pending subtree's last sheet and the length of the
program before that sheet. A join consumes right then left. The log
stores a copy of each new frame and the two consumed frames, with
constant dummy fields at a leaf. All instructions can then be emitted
by one flat map. Neither offsets nor stack operations inspect a key.
-/

namespace HasseJump.CountProgram.Postorder
open Guarded
open Binary (Word)

abbrev Sheet (K : Type) := Bool × Word × List ℕ × List K
abbrev Frame (K : Type) := ℕ × Sheet K
abbrev Action (K : Type) := Frame K × Frame K × Frame K
abbrev Journal (K : Type) := ℕ × List (Frame K) × List (Action K)

def dummy (K : Type) : Frame K := (0,false,[],[],[])

variable {K : Type}

def record (q : Journal K) (t : Sheet K) : Journal K :=
  let a := (q.1,t)
  let z := q.2.1
  let m := q.1 + 2*t.2.2.2.length
  bif t.1 then (m,a :: z,(a,dummy K,dummy K) :: q.2.2) else
    (m,a :: z.tail.tail,(a,z.getD 1 (dummy K),z.getD 0 (dummy K)) :: q.2.2)

def named (d : K) (a : Frame K) := labelRows d a.1 a.2.2.2.2

abbrev Leaf (K : Type) := Word → List ℕ → K → RowLine
abbrev Join (K : Type) :=
  List ℕ → List ℕ → List ℕ → List (Named K) → List (Named K) → K → RowLine

variable (d : K) (leaf : Leaf K) (joinRows : Join K)

def instruction (u : Action K) (x : K) : RowLine :=
  let t := u.1.2
  let l := u.2.1
  let r := u.2.2
  bif t.1 then leaf t.2.1 t.2.2.1 x else
    joinRows t.2.2.1 l.2.2.2.1 r.2.2.2.1 (named d l) (named d r) x

def block (u : Action K) : Program :=
  writes d u.1.1 u.1.2.2.2.2 (instruction d leaf joinRows u)

def output (q : Journal K) : Program :=
  q.2.2.reverse.flatMap (block d leaf joinRows)

def emitAll (l : List (Sheet K)) : Program :=
  output d leaf joinRows (l.foldl record (0,[],[]))

end HasseJump.CountProgram.Postorder

namespace HasseJump.CountProgram.Targets
open Guarded

abbrev Frame := Postorder.Frame Key
abbrev Action := Postorder.Action Key
abbrev Journal := Postorder.Journal Key
abbrev dummy := Postorder.dummy Key
abbrev record := @Postorder.record Key
abbrev named := Postorder.named emptyKey

abbrev instruction (n : ℕ) (w : Weights) :=
  Postorder.instruction emptyKey (leafLine n w) joinLine

abbrev block (n : ℕ) (w : Weights) := Postorder.block emptyKey (leafLine n w) joinLine
abbrev output (n : ℕ) (w : Weights) := Postorder.output emptyKey (leafLine n w) joinLine
abbrev emitAll (n : ℕ) (w : Weights) := Postorder.emitAll emptyKey (leafLine n w) joinLine

def compile (n : ℕ) (w : Weights) (c : Catalog) : Template :=
  complete n c (emitAll n w c.2.2)

def template (p : HasseTreedepth.Param.Poset) (w : Weights) : Template :=
  compile p.code.N w (generate p w)

end HasseJump.CountProgram.Targets
