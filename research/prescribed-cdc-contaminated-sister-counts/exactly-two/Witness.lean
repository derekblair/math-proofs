import Std
namespace TwoSisters
abbrev Fork := Nat × Nat × Nat × Nat × Nat × Nat
def addBasis (B : List Nat) (x : Nat) : List Nat :=
  let y := B.foldl (fun z p => if z.testBit p.log2 then z ^^^ p else z) x
  if y == 0 then B else B ++ [y]

def test (data : List Fork) (lastTags : List Nat)
    (supports : List (Nat × Nat)) (mustNonzero : Bool) : Bool :=
  data.all (fun (x,y,t,n,r,f) =>
    [x,y,t].contains 1 && [x,y,t].contains 2 && [x,y,t].contains 3 &&
    n != 0 && n < 4 && (y != n) == (f == 1) &&
    (r == 0 || f == 1)) &&
  (data.zip data.tail).all (fun ((_,_,_,n,_,_),(x,_,_,_,_,_)) => x == n) &&
  ((data.foldl (fun z (_,y,_,n,r,_) => if r == 1 then z ^^^ y ^^^ n else z) 0 != 0)
     || !mustNonzero) &&
  ((lastTags[0]! ^^^ lastTags[1]!) == data.getLast!.2.2.2.1) &&
  lastTags.all (fun h => h != 0 && h < 4) &&
  let stem := (data.map (fun (_,_,t,_,_,_) => t)) ++ lastTags
  let cols := (supports.zip stem).map (fun ((u,v),c) =>
    ((c <<< (2*u)) ^^^ (c <<< (2*v))) % 256)
  (cols.foldl addBasis []).length == 8

def case0 : Bool := test [(1, 3, 2, 1, 1, 1), (1, 3, 2, 3, 0, 0), (3, 2, 1, 1, 1, 1), (1, 3, 2, 3, 0, 0), (3, 2, 1, 1, 1, 1), (1, 2, 3, 2, 0, 0)] [3, 1] [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4)] true
theorem literal0 : case0 = true := by decide
#print axioms literal0

def case1 : Bool := test [(1, 3, 2, 1, 1, 1), (1, 2, 3, 2, 0, 0), (2, 3, 1, 1, 1, 1), (1, 3, 2, 3, 0, 0), (3, 2, 1, 1, 1, 1), (1, 3, 2, 3, 0, 0)] [2, 1] [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] true
theorem literal1 : case1 = true := by decide
#print axioms literal1

def case3 : Bool := test [(1, 3, 2, 3, 0, 0), (3, 2, 1, 1, 0, 1), (1, 3, 2, 3, 0, 0), (3, 2, 1, 2, 0, 0), (2, 3, 1, 1, 0, 1), (1, 3, 2, 3, 0, 0)] [1, 2] [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] false
theorem literal3 : case3 = true := by decide
#print axioms literal3

theorem row_counts :
    (233*64*2520*3 : Nat) = 112734720 ∧
    233*64*5040*3 = 225469440 ∧
    64*64*5040*3 = 61931520 ∧
    112734720+225469440+61931520 = 400135680 := by decide
#print axioms row_counts
end TwoSisters
