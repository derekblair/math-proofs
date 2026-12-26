import Mathlib
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace BrianInducedGridFourPaths
abbrev Pt := Nat × Nat
def u : Pt := (3,6)
def v : Pt := (15,6)
-- translate original coordinates by (+3,+6) to use Nat pairs
def paths : List (List Pt) := [[(3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (3, 12), (4, 12), (5, 12), (6, 12), (7, 12), (8, 12), (9, 12), (10, 12), (11, 12), (12, 12), (13, 12), (14, 12), (15, 12), (15, 11), (15, 10), (15, 9), (15, 8), (15, 7), (15, 6)], [(3, 6), (3, 5), (3, 4), (3, 3), (3, 2), (3, 1), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (15, 1), (15, 2), (15, 3), (15, 4), (15, 5), (15, 6)], [(3, 6), (4, 6), (5, 6), (6, 6), (6, 7), (6, 8), (6, 9), (7, 9), (8, 9), (9, 9), (9, 8), (9, 7), (9, 6), (9, 5), (9, 4), (9, 3), (10, 3), (11, 3), (12, 3), (12, 4), (12, 5), (12, 6), (13, 6), (14, 6), (15, 6)], [(3, 6), (2, 6), (1, 6), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (1, 15), (2, 15), (3, 15), (4, 15), (5, 15), (6, 15), (7, 15), (8, 15), (9, 15), (10, 15), (11, 15), (12, 15), (13, 15), (14, 15), (15, 15), (16, 15), (17, 15), (18, 15), (18, 14), (18, 13), (18, 12), (18, 11), (18, 10), (18, 9), (18, 8), (18, 7), (18, 6), (17, 6), (16, 6), (15, 6)]]
def inner (p : List Pt) : List Pt := (p.drop 1).take (p.length-2)
def verts : List Pt := [u,v] ++ paths.flatMap inner
def edges : List (Pt × Pt) := paths.flatMap (fun p => List.zip p (p.drop 1))
def adj (p q : Pt) : Bool :=
  (p.1 == q.1 && (p.2+1 == q.2 || q.2+1 == p.2)) ||
  (p.2 == q.2 && (p.1+1 == q.1 || q.1+1 == p.1))
def hasEdge (p q : Pt) : Bool :=
  edges.any (fun e => e == (p,q) || e == (q,p))
def positiveNeighbors (p : Pt) : List Pt := [(p.1+1,p.2),(p.1,p.2+1)]

theorem path_lengths : paths.map (fun p => p.length-1) = [24,24,24,42] := by decide
theorem endpoints : paths.all (fun p => p.head? == some u && p.getLast? == some v) = true := by decide
theorem vertices_nodup : verts.Nodup := by decide
theorem vertex_count : verts.length = 112 := by decide
theorem edge_count : edges.length = 114 := by decide
theorem edges_actual : edges.all (fun e => verts.contains e.1 && verts.contains e.2 && adj e.1 e.2) = true := by decide
theorem induced_grid :
    verts.all (fun p => (positiveNeighbors p).all (fun q =>
      (verts.contains q) == hasEdge p q)) = true := by decide
-- All paths, except their two endpoints, are disjoint since verts.Nodup,
-- and no additional induced nearest-neighbor edge exists since every
-- horizontal/vertical adjacency has a positive neighbor orientation.
#print axioms path_lengths
#print axioms endpoints
#print axioms vertices_nodup
#print axioms vertex_count
#print axioms edge_count
#print axioms edges_actual
#print axioms induced_grid
end BrianInducedGridFourPaths
