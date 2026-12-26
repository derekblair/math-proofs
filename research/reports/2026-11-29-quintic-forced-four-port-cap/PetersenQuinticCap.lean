import Mathlib.Tactic

namespace PetersenQuinticCap

abbrev Edge := Nat × Nat
def outer : List Edge := [(0,1),(1,2),(2,3),(3,4),(4,0)]
def inner : List Edge := [(5,7),(6,8),(7,9),(8,5),(9,6)]
def spokes : List Edge := [(0,5),(1,6),(2,7),(3,8),(4,9)]
def edges : List Edge := outer ++ inner ++ spokes
def thick : List Edge := outer ++ inner ++ outer ++ inner ++ spokes
def adj (x y : Nat) : Bool :=
  edges.any (fun (a,b) => (x == a && y == b) || (x == b && y == a))
def cutSize (m : Nat) : Nat :=
  (thick.filter (fun (a,b) => m.testBit a != m.testBit b)).length

theorem degree5 :
    (List.range 10).all (fun x => (thick.filter (fun (a,b) => a == x || b == x)).length == 5)
       = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem every_cut_at_least_five :
    ((List.range 1024).filter (fun x => x != 0 && x != 1023)).all
      (fun x => decide (5 ≤ cutSize x)) = true := by decide +kernel

def rootCounts (u : Nat) : Nat → Nat → List Nat → Nat
  | 0, v, W => if W.isEmpty && adj v u then 1 else 0
  | n+1, v, W =>
      ((W.filter (adj v)).map (fun x => rootCounts u n x (W.erase x))).sum

theorem petersen_not_hamiltonian :
    rootCounts 0 9 0 ((List.range 10).erase 0) = 0 := by decide

def witness : List Nat := [1,2,3,8,6,9,7,5]

theorem witness_path :
    (witness.zip (witness.drop 1)).all (fun (a,b) => adj a b) = true ∧
      witness.length = 8 ∧ witness.Nodup ∧
      (((List.range 10).erase 0).erase 4).all witness.contains = true ∧
      witness.head? = some 1 ∧ witness.getLast? = some 5 := by decide

#print axioms degree5
#print axioms every_cut_at_least_five
#print axioms petersen_not_hamiltonian
#print axioms witness_path
end PetersenQuinticCap
