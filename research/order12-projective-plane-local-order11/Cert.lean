import Lean
namespace PP12Cyclic

abbrev Pair := Nat × Nat
abbrev Starter := List Pair

def partitions (xs : List Nat) : Nat → List Starter
  | 0 => if xs.isEmpty then [[]] else []
  | n+1 => match xs with
    | [] => []
    | x::ys => ys.flatMap fun y =>
      (partitions (ys.erase y) n).map ((x,y)::·)

def dist (x y : Nat) : Nat :=
  let d := max x y - min x y
  min d (11-d)

def insert (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y::ys => if le x y then x::y::ys else y::insert le x ys

def sort (le : α → α → Bool) : List α → List α
  | [] => []
  | x::xs => insert le x (sort le xs)

def good (S : Starter) : Bool :=
  sort (· ≤ ·) (S.map fun (x,y) => dist x y) == [1,2,3,4,5]

def pairLE (x y : Pair) : Bool := x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)

def scale (a : Nat) (S : Starter) : Starter :=
  sort pairLE (S.map fun (x,y) =>
    let u := (a*x)%11
    let v := (a*y)%11
    (min u v,max u v))

def starters : List Starter :=
   (partitions (List.range 10 |>.map (·+1)) 5).filter good

def reps : List Starter :=
  [[(1,2),(3,6),(4,8),(5,10),(7,9)],
   [(1,2),(3,8),(4,6),(5,9),(7,10)],
   [(1,3),(2,5),(4,9),(6,10),(7,8)],
   [(1,7),(2,5),(3,10),(4,6),(8,9)],
   [(1,10),(2,9),(3,8),(4,7),(5,6)]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allStarterOrbits :
  starters.length = 25 ∧
  starters.all (fun S =>
    reps.any (fun T => (List.range 10).any (fun a => scale (a+1) T == S))) = true :=
  by decide

def impossibleFirstRows : List (List Nat) := [[1,1,2,2,3],[1,0,6,2,0],[1,3,1,2,2]]

theorem rejectedThree :
  impossibleFirstRows.all (fun r => sort (· ≤ ·) r != [1,2,2,2,2]) = true :=
  by decide

#print axioms PP12Cyclic.allStarterOrbits
#print axioms PP12Cyclic.rejectedThree
end PP12Cyclic
