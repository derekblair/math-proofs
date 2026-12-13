import Mathlib
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace AllPairTypeWitnesses
abbrev Frontier := List (Nat × Nat)
def add (key value : Nat) : Frontier → Frontier
  | [] => [(key,value)]
  | (i,k)::xs => if i == key then (i,k+value)::xs else (i,k)::add key value xs
def transfer (pre : List Nat) (f : Frontier) : Frontier :=
  f.foldl (fun acc (mask,w) =>
    (pre.zipIdx).foldl (fun out (p,i) =>
      if (!mask.testBit i) && (p &&& mask) == p then add (mask+2^i) w out else out) acc) []
def iterateFrontier (g : Frontier → Frontier) : Nat → Frontier → Frontier
  | 0, x => x
  | k+1,x => iterateFrontier g k (g x)
def total (p : List Nat) :=
  ((iterateFrontier (transfer p) p.length [(0,1)]).find? (fun s => s.1 == 2^p.length-1)).getD (0,0) |>.2
def addConstraint (p : List Nat) (i j : Nat) : List Nat :=
  p.zipIdx |>.map (fun (r,k) => if j == k then r ||| 2^i else r)
def qs (m : Nat) := (List.range m).flatMap fun i => ((List.range m).filter (i < ·)).map (i,·)
def canonical (m : Nat) (p : List Nat) := (qs m).map fun (i,j) => total (addConstraint p i j)
def fourteen : List Nat := [0,48,4032,4080,0,16,0,64,128,256,512,1024,4087,8183]
def seventeen : List Nat := [0,112,32640,32752,0,16,32,0,128,256,512,1024,2048,4096,8192,32758,65526]
def twentyone : List Nat := [0,96,8064,8160,8160,0,32,0,128,256,512,1024,2048,8171,16363,8167,40935,73703,139239,270311,532455]
def closure (p : List Nat) : List Nat :=
  (List.range p.length).foldl (fun acc k =>
    acc.map (fun mask => if mask.testBit k then mask ||| acc[k]?.getD 0 else mask)) p
def misses (m : Nat) (p : List Nat) (x : Nat) : List Nat :=
  (List.range m).filter (fun i => !((p[i]?.getD 0).testBit x || (p[x]?.getD 0).testBit i))
def noReverseOrLoop (m : Nat) (p : List Nat) : Bool :=
  let e := closure p
  (e.zipIdx.all (fun (pred,i) => !pred.testBit i)) &&
    ((List.range m).all (fun i => (List.range m).all (fun j => !(e[i]?.getD 0).testBit j)))
theorem omission17 :
    noReverseOrLoop 4 seventeen = true ∧
    ((List.range 13).map (fun i => misses 4 (closure seventeen) (i+4))) =
      [[0,2],[0,2],[0,2],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,3],[0,3]] := by
  decide +kernel
theorem omission21 :
    noReverseOrLoop 5 twentyone = true ∧
    ((List.range 16).map (fun i => misses 5 (closure twentyone) (i+5))) =
      [[0,2],[0,2],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],
       [2,4],[2,4],[3,4],[3,4],[3,4],[3,4],[3,4],[3,4]] := by
  decide +kernel
theorem counts17 :
    total seventeen = 54230 ∧ canonical 4 seventeen = [36707,40986,45430,36465,44880,40205] := by
  decide +kernel
theorem counts21 :
    total twentyone = 2159808 ∧ canonical 5 twentyone =
      [1588944,1844304,1958880,2057664,1484448,1751232,1958880,1484448,1844304,1588944] := by
  decide +kernel
theorem fails17 :
    (canonical 4 seventeen).all (fun c => decide (2*total seventeen < 3*c)) = true := by
  rw [counts17.1,counts17.2]
  decide
theorem fails21 :
    (canonical 5 twentyone).all (fun c => decide (2*total twentyone < 3*c)) = true := by
  rw [counts21.1,counts21.2]
  decide

theorem omission14 :
    noReverseOrLoop 4 fourteen = true ∧
    ((List.range 10).map (fun i => misses 4 (closure fourteen) (i+4))) =
      [[0,2],[0,2],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[3],[3]] := by
  decide +kernel
theorem counts14 :
    total fourteen = 6192 ∧ canonical 4 fourteen = [4584,5292,5664,4200,5088,4512] := by
  decide +kernel
theorem fails14 :
    (canonical 4 fourteen).all (fun c => decide (2*total fourteen < 3*c)) = true := by
  rw [counts14.1,counts14.2]
  decide
#print axioms omission14
#print axioms counts14
#print axioms fails14
#print axioms omission17
#print axioms omission21
#print axioms counts17
#print axioms counts21
#print axioms fails17
#print axioms fails21
end AllPairTypeWitnesses
