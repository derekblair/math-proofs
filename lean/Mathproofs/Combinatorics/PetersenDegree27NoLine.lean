import Mathproofs.Combinatorics.PetersenCyclicNineOrbits

/-! The exceptional first-stage quotient directions contain no full
projective line. The embedding of the doubled-square subgraphs in the
other ten representatives is certified in the companion replay. -/
namespace Mathproofs.PetersenDegree27NoLine
open Mathproofs.PetersenCyclicNineOrbits
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def normalize (v : List Nat) : List Nat :=
  let a := (v.find? (fun x => x != 0)).getD 0
  v.map (fun x => a*x%3)

def add (v w : List Nat) : List Nat :=
  normalize ((v.zip w).map fun (x,y) => (x+y)%3)

def sub (v w : List Nat) : List Nat :=
  normalize ((v.zip w).map fun (x,y) => (x+3-y)%3)

def bad : List (List Nat) :=
  (([1,11,12] : List Nat).flatMap (fun i =>
    autos.map fun p => normalize (transported reps[i]! p false))).eraseDups

theorem count : bad.length = 32 := by decide

theorem no_line :
    bad.all (fun a => bad.all (fun b =>
      a == b || !(bad.contains (add a b)) || !(bad.contains (sub a b)))) = true := by decide

#print axioms count
#print axioms no_line

end Mathproofs.PetersenDegree27NoLine
