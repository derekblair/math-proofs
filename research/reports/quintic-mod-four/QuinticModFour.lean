import Mathlib

namespace QuinticModFour
open Finset

/-- Each coordinate on either side occurs twice in the six mismatched
terms. All the terms above the shared parity therefore vanish modulo 4. -/
theorem mismatch_reduction (a b c d e f x y : ℕ)
    (ha : a % 2 = x) (hb : b % 2 = x) (hc : c % 2 = x)
    (hd : d % 2 = y) (he : e % 2 = y) (hf : f % 2 = y) :
    (a*e+a*f+b*d+b*f+c*d+c*e) % 4 = (2*x*y) % 4 := by
  let A := a / 2
  let B := b / 2
  let C := c / 2
  let D := d / 2
  let E := e / 2
  let F := f / 2
  have aa : a = x + 2*A := by dsimp [A]; omega
  have bb : b = x + 2*B := by dsimp [B]; omega
  have cc : c = x + 2*C := by dsimp [C]; omega
  have dd : d = y + 2*D := by dsimp [D]; omega
  have ee : e = y + 2*E := by dsimp [E]; omega
  have ff : f = y + 2*F := by dsimp [F]; omega
  rw [aa,bb,cc,dd,ee,ff]
  let z := x*y + (A+B+C)*y + x*(D+E+F) + A*E+A*F+B*D+B*F+C*D+C*E
  have heq : (x + 2*A)*(y + 2*E)+(x + 2*A)*(y + 2*F)+
      (x + 2*B)*(y + 2*D)+(x + 2*B)*(y + 2*F)+
      (x + 2*C)*(y + 2*D)+(x + 2*C)*(y + 2*E) = 2*x*y+4*z := by
    dsimp [z]
    ring
  rw [heq]
  omega

def capEdges : List (Nat × Nat) :=
  (List.range 3).flatMap (fun a => [3,4,5,6].map (fun b => (a,b))) ++
    [(3,6),(4,5),(5,6)]

def seam : Array Nat := #[0,1,3,2,4]

def edges : List (Nat × Nat) := capEdges ++
  capEdges.map (fun (a,b) => (a+7,b+7)) ++
  (List.range 5).map (fun a => (a,seam[a]!+7))

def near (a b : Nat) : Bool := edges.contains (a,b) || edges.contains (b,a)

def undirectedCycleCount : Nat :=
  let go (f : Nat → List Nat → Nat) (v : Nat) (R : List Nat) :=
    R.foldl (fun w j => if near v j then w + f j (R.erase j) else w) 0
  let rec visit (first fuel v : Nat) (R : List Nat) : Nat :=
    match fuel with
    | 0 => if R.isEmpty && near v 0 && first < v then 1 else 0
    | fuel+1 => go (visit first fuel) v R
  let others := List.range' 1 13
  others.foldl (fun c j => if near 0 j then c + visit j 12 j (others.erase j) else c) 0

def closedReachableWithout (D : List Nat) : Bool :=
  let R := (List.range 14).filter (!D.contains ·)
  let rec go (fuel : Nat) (seen : List Nat) : List Nat :=
    match fuel with
    | 0 => seen
    | fuel+1 => go fuel (R.filter fun j => seen.contains j || seen.any (near j))
  (go 13 (R.take 1)).length == R.length

def deletionCertificate : Bool :=
  (List.range 5).all fun k => ((List.range 14).sublistsLen k).all closedReachableWithout

theorem exact_cycle_count : undirectedCycleCount = 4310 := by native_decide
theorem exact_deletion_certificate : deletionCertificate = true := by native_decide
theorem exact_not_divisible : undirectedCycleCount % 4 = 2 := by rw [exact_cycle_count]

#print axioms mismatch_reduction
#print axioms exact_cycle_count
#print axioms exact_deletion_certificate
end QuinticModFour
