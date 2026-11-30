import Std

namespace DoubleRareBlock

inductive Tree where
  | tag (left right : Nat)
  | fork (left right : Tree)
  deriving Repr
open Tree

def readHues : Tree → List Nat → Nat × Bool × List Nat
  | tag _ _, [] => (0, false, [])
  | tag _ _, h :: hs => (h, h != 0 && h < 4, hs)
  | fork a b, hs =>
    let (r, ok1, xs) := readHues a hs
    let (s, ok2, ys) := readHues b xs
    (r ^^^ s, ok1 && ok2 && r != s, ys)

def flatten : Tree → List (Nat × Nat)
  | tag u v => [(u,v)]
  | fork a b => flatten a ++ flatten b

def addBasis (B : List Nat) (x : Nat) : List Nat :=
  let y := B.foldl (fun q p => if q.testBit p.log2 then q ^^^ p else q) x
  if y == 0 then B else B ++ [y]

def vec (u v h k : Nat) : Nat := (h <<< (2*u)) ^^^ (k <<< (2*v))

def dot (a b : Nat) : Nat :=
  (List.range 12).foldl
    (fun p j => p ^^^ if a.testBit j && b.testBit j then 1 else 0) 0

structure Row where
  hues : List Nat
  dual : Nat
  rhs : Nat

def valid (t : Tree) (dimension : Nat) (R : Row) : Bool :=
  let (h, ok, rest) := readHues t R.hues
  let C := (flatten t).zip R.hues
  let cols := C.map fun ((u,v),c) => vec u v c c % (2^dimension)
  let base := C.foldl (fun a ((u,v),c) =>
    let x := if c == 1 then 2 else 1
    a ^^^ vec u v x (x ^^^ c)) 0
  h == 1 && ok && rest.isEmpty &&
  R.dual > 0 && R.dual < 2^dimension &&
  cols.all (fun p => dot p R.dual == 0) &&
  (cols.foldl addBasis []).length == dimension-1 &&
  R.rhs == (1 ^^^ dot base R.dual)

def cover (t : Tree) (dimension : Nat) (R : List Row) : Bool :=
  R.all (valid t dimension) &&
  R.foldl (fun z r => z ^^^ r.dual) 0 == 0 &&
  R.foldl (fun b r => b ^^^ r.rhs) 0 == 1

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

-- Type 4 prescribed tagged stencil.
theorem stencil0 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 0 4)) (tag 1 3)) (fork (fork (fork (tag 2 4) (tag 3 5)) (tag 1 5)) (tag 0 5))) (fork (tag 2 5) (tag 3 4))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 68, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 341, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 257, 0⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil1 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 0 4)) (tag 1 3)) (fork (fork (fork (tag 2 5) (tag 3 4)) (tag 1 5)) (tag 0 5))) (fork (tag 2 4) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 68, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 257, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 341, 1⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil2 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 0 4)) (tag 1 5)) (fork (fork (fork (tag 2 4) (tag 3 5)) (tag 1 3)) (tag 0 5))) (fork (tag 2 5) (tag 3 4))) 10 [⟨[2, 3, 3, 3, 1, 3, 3, 2, 1, 2], 12, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 64, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 1, 1, 1, 2], 76, 1⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil3 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 0 4)) (tag 1 5)) (fork (fork (fork (tag 2 5) (tag 3 4)) (tag 1 3)) (tag 0 5))) (fork (tag 2 4) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 3, 3, 2, 1, 2], 12, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 64, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 1, 1, 1, 2], 76, 1⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil4 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 0 5)) (tag 1 3)) (fork (fork (fork (tag 2 4) (tag 3 5)) (tag 1 5)) (tag 0 4))) (fork (tag 2 5) (tag 3 4))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 68, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 340, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 256, 1⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil5 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 0 5)) (tag 1 3)) (fork (fork (fork (tag 2 5) (tag 3 4)) (tag 1 5)) (tag 0 4))) (fork (tag 2 4) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 68, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 256, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 340, 0⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil6 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 0 5)) (tag 1 5)) (fork (fork (fork (tag 2 5) (tag 3 4)) (tag 1 3)) (tag 0 4))) (fork (tag 2 4) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 3, 3, 2, 1, 2], 12, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 64, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 1, 1, 1, 2], 76, 1⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil7 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 1 3)) (tag 0 4)) (fork (fork (fork (tag 2 4) (tag 3 5)) (tag 0 5)) (tag 1 5))) (fork (tag 2 5) (tag 3 4))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 68, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 341, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 257, 0⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil8 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 1 3)) (tag 0 4)) (fork (fork (fork (tag 2 5) (tag 3 4)) (tag 0 5)) (tag 1 5))) (fork (tag 2 4) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 68, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 257, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 341, 1⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil9 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 1 3)) (tag 0 5)) (fork (fork (fork (tag 2 4) (tag 3 5)) (tag 0 4)) (tag 1 5))) (fork (tag 2 5) (tag 3 4))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 68, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 340, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 256, 1⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil10 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 1 3)) (tag 0 5)) (fork (fork (fork (tag 2 5) (tag 3 4)) (tag 0 4)) (tag 1 5))) (fork (tag 2 4) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 68, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 256, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 340, 0⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil11 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 1 5)) (tag 0 4)) (fork (fork (fork (tag 2 4) (tag 3 5)) (tag 0 5)) (tag 1 3))) (fork (tag 2 5) (tag 3 4))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 64, 1⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 337, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 257, 0⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil12 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 1 5)) (tag 0 4)) (fork (fork (fork (tag 2 5) (tag 3 4)) (tag 0 5)) (tag 1 3))) (fork (tag 2 4) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 64, 1⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 257, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 337, 0⟩] = true := by decide
-- Type 4 prescribed tagged stencil.
theorem stencil13 : cover (fork (fork (fork (fork (fork (tag 2 3) (tag 4 5)) (tag 1 5)) (tag 0 5)) (fork (fork (fork (tag 2 5) (tag 3 4)) (tag 0 4)) (tag 1 3))) (fork (tag 2 4) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 64, 1⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 256, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 336, 1⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil14 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 4)) (tag 3 4)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 4 5)) (tag 0 5))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 341, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 321, 0⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil15 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 4)) (tag 4 5)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 3 4)) (tag 0 5))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 84, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 64, 1⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil16 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 5)) (tag 3 4)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 4 5)) (tag 0 4))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 340, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 320, 1⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil17 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 5)) (tag 4 5)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 3 4)) (tag 0 4))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 84, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 64, 1⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil18 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 3 4)) (tag 0 4)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 0 5)) (tag 4 5))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 341, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 321, 0⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil19 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 3 4)) (tag 0 5)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 0 4)) (tag 4 5))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 340, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 320, 1⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil20 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 4 5)) (tag 0 4)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 0 5)) (tag 3 4))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 84, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 64, 1⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil21 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 4 5)) (tag 0 5)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 0 4)) (tag 3 4))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 84, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 64, 1⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil22 : cover (fork (fork (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 0 4)) (tag 3 4)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 4 5)) (tag 0 5))) (fork (tag 1 2) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 321, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 341, 1⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil23 : cover (fork (fork (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 0 4)) (tag 4 5)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 3 4)) (tag 0 5))) (fork (tag 1 2) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 3, 3, 2, 1, 2], 768, 0⟩, ⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 64, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 1, 1, 1, 2], 832, 0⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil24 : cover (fork (fork (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 0 5)) (tag 3 4)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 4 5)) (tag 0 4))) (fork (tag 1 2) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 320, 1⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 16, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 340, 0⟩] = true := by decide
-- Type 8 prescribed tagged stencil.
theorem stencil25 : cover (fork (fork (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 0 5)) (tag 4 5)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 3 4)) (tag 0 4))) (fork (tag 1 2) (tag 3 5))) 10 [⟨[2, 3, 3, 3, 1, 3, 3, 2, 1, 2], 771, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 64, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 1, 1, 1, 2], 835, 1⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil26 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 4)) (tag 2 4)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 3 4)) (tag 0 5))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 273, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 341, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 64, 1⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil27 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 4)) (tag 2 4)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 3 4)) (tag 0 5))) (fork (tag 1 3) (tag 2 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 273, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 64, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 341, 0⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil28 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 4)) (tag 3 4)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 2 4)) (tag 0 5))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 3, 3, 2, 1, 2], 768, 0⟩, ⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 1, 1, 1, 2], 784, 0⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil29 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 4)) (tag 3 4)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 2 4)) (tag 0 5))) (fork (tag 1 3) (tag 2 5))) 10 [⟨[2, 3, 3, 3, 1, 3, 3, 2, 1, 2], 768, 0⟩, ⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 1, 1, 1, 2], 784, 0⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil30 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 5)) (tag 2 4)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 3 4)) (tag 0 4))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 272, 1⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 340, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 64, 1⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil31 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 5)) (tag 2 4)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 3 4)) (tag 0 4))) (fork (tag 1 3) (tag 2 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 272, 1⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 64, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 340, 1⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil32 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 5)) (tag 3 4)) (fork (fork (fork (tag 1 3) (tag 2 5)) (tag 2 4)) (tag 0 4))) (fork (tag 1 5) (tag 2 3))) 10 [⟨[2, 3, 3, 3, 1, 3, 3, 2, 1, 2], 771, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 1, 1, 1, 2], 787, 1⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil33 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 0 5)) (tag 3 4)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 2 4)) (tag 0 4))) (fork (tag 1 3) (tag 2 5))) 10 [⟨[2, 3, 3, 3, 1, 3, 3, 2, 1, 2], 771, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 1⟩, ⟨[2, 3, 3, 3, 1, 2, 1, 1, 1, 2], 787, 1⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil34 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 2 4)) (tag 0 4)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 0 5)) (tag 3 4))) (fork (tag 1 3) (tag 2 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 273, 0⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 64, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 341, 0⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil35 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 2 4)) (tag 0 5)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 0 4)) (tag 3 4))) (fork (tag 1 3) (tag 2 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 272, 1⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 64, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 340, 1⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil36 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 3 4)) (tag 0 4)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 0 5)) (tag 2 4))) (fork (tag 1 3) (tag 2 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 1⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 321, 0⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 341, 0⟩] = true := by decide
-- Type 10 prescribed tagged stencil.
theorem stencil37 : cover (fork (fork (fork (fork (fork (tag 1 2) (tag 3 5)) (tag 3 4)) (tag 0 5)) (fork (fork (fork (tag 1 5) (tag 2 3)) (tag 0 4)) (tag 2 4))) (fork (tag 1 3) (tag 2 5))) 10 [⟨[2, 3, 3, 3, 1, 2, 2, 2, 1, 2], 16, 1⟩, ⟨[2, 3, 3, 3, 2, 1, 2, 2, 2, 1], 4, 0⟩, ⟨[3, 2, 3, 3, 1, 2, 2, 2, 2, 1], 320, 1⟩, ⟨[3, 2, 3, 3, 2, 1, 2, 2, 1, 2], 340, 1⟩] = true := by decide
#print axioms stencil0
#print axioms stencil1
#print axioms stencil2
#print axioms stencil3
#print axioms stencil4
#print axioms stencil5
#print axioms stencil6
#print axioms stencil7
#print axioms stencil8
#print axioms stencil9
#print axioms stencil10
#print axioms stencil11
#print axioms stencil12
#print axioms stencil13
#print axioms stencil14
#print axioms stencil15
#print axioms stencil16
#print axioms stencil17
#print axioms stencil18
#print axioms stencil19
#print axioms stencil20
#print axioms stencil21
#print axioms stencil22
#print axioms stencil23
#print axioms stencil24
#print axioms stencil25
#print axioms stencil26
#print axioms stencil27
#print axioms stencil28
#print axioms stencil29
#print axioms stencil30
#print axioms stencil31
#print axioms stencil32
#print axioms stencil33
#print axioms stencil34
#print axioms stencil35
#print axioms stencil36
#print axioms stencil37
end DoubleRareBlock
