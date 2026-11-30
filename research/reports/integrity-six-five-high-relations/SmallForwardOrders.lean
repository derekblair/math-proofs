import Mathlib

namespace SmallForwardOrders

abbrev Edge := ℕ × ℕ

def vertices (n : ℕ) := List.range n

def forward (n : ℕ) : List Edge :=
  (vertices n).flatMap fun i => ((vertices n).filter (fun j => i<j)).map fun j => (i,j)

def edge (n m : ℕ) (e : Edge) : Bool := m.testBit ((forward n).idxOf e)

def precedes (p : List ℕ) (x y : ℕ) : Bool := decide (p.idxOf x < p.idxOf y)

/-- Finite enumerator, defined by adding the next unused label. -/
def permutes : ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, _, p => [p]
  | k+1, labels, p =>
    (labels.filter (fun i => !p.contains i)).flatMap fun i => permutes k labels (p++[i])

def extensions (n m : ℕ) : List (List ℕ) :=
  (permutes n (vertices n) []).filter fun p =>
    (forward n).all fun e => !edge n m e || precedes p e.1 e.2

def balanced (n m : ℕ) : Bool :=
  let L := extensions n m
  (forward n).any fun e =>
    let a := (L.filter fun p => precedes p e.1 e.2).length
    decide (L.length ≤ 3*a ∧ 3*a ≤ 2*L.length)

def transitive (n m : ℕ) : Bool :=
  (vertices n).all fun i => (vertices n).all fun j => (vertices n).all fun k =>
    if i<j ∧ j<k then !(edge n m (i,j) && edge n m (j,k)) || edge n m (i,k)
    else true

def covered (n m : ℕ) : Bool :=
  !transitive n m || ((forward n).all (edge n m) || balanced n m)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem checked (n : Fin 5) :
    (List.range (2^(forward n).length)).all (covered n) = true := by
  fin_cases n <;> decide +kernel

theorem every_forward_code (n : Fin 5) (m : ℕ)
    (hm : m < 2^(forward n).length) (hT : transitive n m = true) :
    (forward n).all (edge n m) = true ∨ balanced n m = true := by
  have h := (List.all_eq_true.mp (checked n)) m (List.mem_range.mpr hm)
  simpa [covered,hT,Bool.or_eq_true] using h

#print axioms checked
#print axioms every_forward_code
end SmallForwardOrders
