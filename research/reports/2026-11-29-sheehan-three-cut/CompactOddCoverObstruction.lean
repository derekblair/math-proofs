set_option maxHeartbeats 0
set_option maxRecDepth 250000

namespace SheehanFourteen

def n : Nat := 14
def vs : List Nat := List.range n
def blue : List (Nat × Nat) := [(10, 8), (8, 12), (12, 10), (7, 5), (5, 2), (2, 7), (13, 4), (4, 1), (1, 13), (0, 6), (6, 11), (11, 3), (3, 9), (9, 0)]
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

def blueNbr (i : Nat) : Nat :=
  vs.foldl (fun m v => if symAdj blue i v then m ||| pow2 v else m) 0
def nbrMasks := vs.map blueNbr
def spread (active S : Nat) : Nat :=
  (vs.foldl (fun m i => if S.testBit i then m ||| (nbrMasks[i]?.getD 0) else m) S) &&& active
def comp (active i : Nat) : Nat := vs.foldl (fun S _ => spread active S) (pow2 i)
def positiveDefect (a k : Nat) : Bool :=
  let b := (a+k)%n
  let active := vs.foldl (fun m i => if (i+n-a)%n == 0 || (i+n-a)%n >= k
                                    then m ||| pow2 i else m) 0
  vs.any fun i =>
    if active.testBit i then
      let C := comp active i
      !C.testBit a && !C.testBit b && (count C.testBit)%2 == 1
    else false
def allDefectsPositive : Bool :=
  vs.all fun a => (List.range (n-2)).all fun i => positiveDefect a (i+1)
def alt : List Nat := [0, 1, 2, 3, 4, 5, 7, 6, 11, 10, 9, 8, 12, 13]
def alternate : Bool :=
  alt.length == n && alt.eraseDups.length == n && alt.all (· < n) &&
  alt != vs &&
  (alt.zip (alt.drop 1 ++ alt.take 1)).all (fun (u,v) => symAdj allEdges u v)

theorem quartic_checked : quartic = true := by decide
theorem no_nontrivial_small_cut_checked : nontrivialCuts = true := by decide
theorem all_protected_interval_defects_positive : allDefectsPositive = true := by decide
theorem alternate_checked : alternate = true := by decide
#print axioms quartic_checked
#print axioms no_nontrivial_small_cut_checked
#print axioms all_protected_interval_defects_positive
#print axioms alternate_checked

end SheehanFourteen
