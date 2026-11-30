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

def exceptional : Tree :=
  fork
    (fork
      (fork (fork (fork (tag 2 4) (tag 3 5)) (tag 1 3)) (tag 0 5))
      (fork (fork (fork (tag 2 5) (tag 3 4)) (tag 0 4)) (tag 1 2)))
    (fork (tag 2 3) (tag 4 5))

def ordinaryRankWitness (word : List Nat) (special : Nat) : Bool :=
  let (h, ok, rest) := readHues exceptional word
  let T := (flatten exceptional).zip word
  let ord := (T.filter (fun ((u,_),_) => u >= 2)).map
     (fun ((u,v),c) => vec (u-2) (v-2) c c % 64)
  let pair := (T.filter (fun ((u,v),_) => u == special || v == special)).map Prod.snd
  h == 1 && ok && rest.isEmpty &&
  (ord.foldl addBasis []).length == 6 &&
  pair.length == 2 && pair[0]! != pair[1]!

theorem first_distinguished_pair :
    ordinaryRankWitness [2,3,2,2,1,3,3,2,1,2] 0 = true := by decide
theorem second_distinguished_pair :
    ordinaryRankWitness [2,3,3,3,1,3,3,2,1,2] 1 = true := by decide
#print axioms first_distinguished_pair
#print axioms second_distinguished_pair

end DoubleRareBlock
