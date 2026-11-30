import Std
namespace AdjacentSistersY

def add (B : List Nat) (x : Nat) : List Nat :=
 let y := B.foldl (fun z p => if z.testBit p.log2 then z ^^^ p else z) x
 if y == 0 then B else B ++ [y]

def G : List (Nat × Nat) :=
 [(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def entry : List Nat := [2, 1, 1]
def forks : List (Nat × Nat × Nat) := [(1, 2, 3), (3, 1, 2), (2, 1, 3), (3, 2, 1)]
def pair : List Nat := [1, 3, 3, 2]
def checked : Bool :=
  (entry.zip [1,2,3]).all (fun (a,b) => a != b && a != 0 && a < 4) &&
  (entry.zip [1,2,3]).foldl (fun v (a,b) => v ^^^ a ^^^ b) 0 != 0 &&
  forks[0]!.1 == entry[2]! &&
  (forks.zip forks.tail).all (fun ((_,_,z),(x,_,_)) => z == x) &&
  forks.all (fun (a,b,c) => [a,b,c].contains 1 && [a,b,c].contains 2 && [a,b,c].contains 3) &&
  pair[0]! ^^^ pair[1]! == entry[0]! &&
  pair[2]! ^^^ pair[3]! == entry[1]! &&
  pair.all (fun x => x != 0 && x < 4) &&
  let H := forks.map (fun (_,b,_) => b) ++ pair
  let C := (G.zip H).map (fun ((a,b),h) =>
    ((h <<< (2*a)) ^^^ (h <<< (2*b))) % 256)
  (C.foldl add []).length == 8

theorem literal_y : checked = true := by decide
theorem composition_count : (2532*233*16*16 : Nat) = 151028736 := by decide
#print axioms literal_y
#print axioms composition_count
end AdjacentSistersY

example : 9 * 151028736 = (1359258624 : Nat) := by decide
