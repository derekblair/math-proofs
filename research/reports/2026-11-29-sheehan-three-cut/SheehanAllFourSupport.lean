set_option maxHeartbeats 0
set_option maxRecDepth 250000

namespace SheehanAllFourSupport

def n : Nat := 15
def vs : List Nat := List.range n
def blue : List (Nat × Nat) := [(11, 0), (0, 13), (13, 11), (6, 3), (3, 1), (1, 4), (4, 6), (12, 7), (7, 14), (14, 9), (9, 12), (2, 8), (8, 5), (5, 10), (10, 2)]
def red : List (Nat × Nat) := vs.map fun i => (i, (i+1)%n)
def allEdges : List (Nat × Nat) := red ++ blue
def pow2 (i : Nat) : Nat := 1 <<< i
def count (p : Nat → Bool) : Nat := (vs.filter p).length
def symAdj (es : List (Nat × Nat)) (a b : Nat) : Bool :=
  es.any fun (x, y) => (a == x && b == y) || (a == y && b == x)
def quartic : Bool :=
  allEdges.length == 2*n &&
  allEdges.all (fun (u,v) => u < n && v < n && u != v) &&
  (allEdges.map (fun (u,v) => min u v * n + max u v)).eraseDups.length == 2*n &&
  vs.all (fun v => count (symAdj allEdges v) == 4)
def cut (S : Nat) : Nat := (allEdges.filter fun (u,v) => S.testBit u != S.testBit v).length
def nontrivialCuts : Bool :=
  (List.range (pow2 (n-1))).all fun i =>
    let S := 2*i+1
    let k := count S.testBit
    if k < 2 || k > n-2 then true else cut S >= 6


/-- Color 4 is red; 0–3 are the complementary components. -/
def nbr : List (List (Nat × Nat)) :=
  [[(1,4),(14,4),(13,0),(11,0)],
   [(2,4),(0,4),(4,1),(3,1)],
   [(3,4),(1,4),(8,3),(10,3)],
   [(4,4),(2,4),(1,1),(6,1)],
   [(5,4),(3,4),(6,1),(1,1)],
   [(6,4),(4,4),(10,3),(8,3)],
   [(7,4),(5,4),(3,1),(4,1)],
   [(8,4),(6,4),(14,2),(12,2)],
   [(9,4),(7,4),(5,3),(2,3)],
   [(10,4),(8,4),(12,2),(14,2)],
   [(11,4),(9,4),(2,3),(5,3)],
   [(12,4),(10,4),(0,0),(13,0)],
   [(13,4),(11,4),(7,2),(9,2)],
   [(14,4),(12,4),(11,0),(0,0)],
   [(0,4),(13,4),(9,2),(7,2)]]
def taggedEdges : List ((Nat × Nat) × Nat) :=
  (red.map fun e => (e,4)) ++
  (blue.zip [0,0,0,1,1,1,1,2,2,2,2,3,3,3,3])
def neighborsChecked : Bool :=
  vs.all fun i =>
    let row := nbr[i]?.getD []
    row.length == 4 && (row.map Prod.fst).eraseDups.length == 4 &&
    row.all (fun (j,c) => taggedEdges.any (fun ((a,b),d) =>
      c == d && ((a == i && b == j) || (a == j && b == i))))

def pathCount (forbid first curr seen : Nat) : Nat → Nat
  | 0 => if first < curr && (nbr[curr]?.getD []).any (fun (j,c) => j == 0 && c != forbid)
              then 1 else 0
  | fuel + 1 => (nbr[curr]?.getD []).foldl (fun s (j,c) =>
        if c != forbid && !seen.testBit j then
          s + pathCount forbid (if first == n then j else first) j (seen ||| pow2 j) fuel
        else s) 0

def countCycles (forbid : Nat) := pathCount forbid n 0 1 (n-1)
def alt := [0, 1, 2, 3, 4, 6, 7, 8, 5, 10, 11, 12, 9, 14, 13]
def alternate : Bool :=
  alt.length == n && alt.eraseDups.length == n && alt.all (· < n) &&
  alt != vs &&
  (alt.zip (alt.drop 1 ++ alt.take 1)).all (fun (u,v) => symAdj allEdges u v)

theorem quartic_checked : quartic = true := by decide
theorem local_cycle_colors_checked : neighborsChecked = true := by decide
def intervalMask (a k : Nat) : Nat :=
  (List.range k).foldl (fun acc j => acc ||| pow2 ((a+j)%n)) 0
def intervalCutCheck : Bool :=
  vs.all fun a => (List.range (n-3)).all fun k => cut (intervalMask a (k+2)) >= 6
def masks : List Nat := ([[11,0,13], [6,3,1,4], [12,7,14,9], [2,8,5,10]] : List (List Nat)).map
  (fun l => l.foldl (fun a i => a ||| pow2 i) 0)
def componentUnionCutCheck : Bool :=
  (List.range 14).all fun j =>
    cut (masks.zipIdx.foldl (fun a (m,i) => if (j+1).testBit i then a ||| m else a) 0) >= 6
theorem nontrivial_cut_minimum_six :
    intervalCutCheck = true ∧ componentUnionCutCheck = true ∧ cut 3 = 6 := by decide
theorem alternate_checked : alternate = true := by decide

/-- Index 5 forbids no color. Starting at 0 and imposing first < last
    counts each undirected spanning cycle once. -/
theorem all_cycles : countCycles 5 = 371 := by decide
theorem only_red_when_avoiding_one_blue_component :
    countCycles 0 = 1 ∧ countCycles 1 = 1 ∧ countCycles 2 = 1 ∧ countCycles 3 = 1 := by decide

#print axioms quartic_checked
#print axioms local_cycle_colors_checked
#print axioms nontrivial_cut_minimum_six
#print axioms alternate_checked
#print axioms all_cycles
#print axioms only_red_when_avoiding_one_blue_component
end SheehanAllFourSupport
