import Mathlib

/-!
# Kernel certificate for the rank-three elementary-two tetrahedron quotient

The normalized quotient has sheet group `(Z/2)^3` and independent gains
`1, 2, 4` on the three non-tree edges. The finite statement below checks the
uniform length-four tetrahedron subdivision used in the paper proof.
It does not formalize the cover-lifting argument or the full conjecture.
-/
namespace Mathproofs.ErdosGyarfasRankThreeSubdivision

set_option maxRecDepth 4096

def flip (sheet gain : Nat) : Nat :=
  if gain = 0 then sheet
  else if (sheet / gain) % 2 = 0 then sheet + gain else sheet - gain

def baseEdges : List (Nat × Nat × Nat) :=
  [(0,1,0), (0,2,0), (0,3,0), (1,2,1), (1,3,2), (2,3,4)]

def quotientEdges : List (Nat × Nat) :=
  (List.range 8).flatMap fun sheet =>
    baseEdges.map fun (u,v,g) => (4 * sheet + u, 4 * flip sheet g + v)

def adjacent (a b : Nat) : Bool :=
  quotientEdges.contains (a,b) || quotientEdges.contains (b,a)

def adjacentTo (a : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => adjacent a b && adjacentTo b rest

def isPath : List Nat → Bool
  | [] => false
  | a :: rest => adjacentTo a rest

def branches : List Nat := [0,7,24,31]

def paths : List (List Nat) :=
  [[0,1,6,4,7], [0,2,19,25,24], [0,3,9,14,31],
   [7,13,10,27,24], [7,22,20,21,31], [24,26,29,28,31]]

def interiors : List Nat :=
  paths.flatMap fun p => (p.drop 1).take 3

def endpointPairs : List (Nat × Nat) :=
  paths.map fun p => (p.headD 32, p.getLastD 32)

/-- The six named paths are disjoint away from their four endpoints. -/
theorem rankThreeSubdivision :
    branches.length = 4 ∧
    endpointPairs = [(0,7), (0,24), (0,31), (7,24), (7,31), (24,31)] ∧
    paths.all (fun p => p.length == 5 && isPath p) = true ∧
    interiors.length = 18 ∧
    (branches ++ interiors).Nodup ∧
    (branches ++ interiors).all (fun v => decide (v < 32)) = true := by
  decide

#print axioms rankThreeSubdivision

end Mathproofs.ErdosGyarfasRankThreeSubdivision
