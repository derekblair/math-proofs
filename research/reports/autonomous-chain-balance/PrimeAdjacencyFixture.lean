import Init
namespace MathProofs.Research.PrimeAdjacencyFixture
def vs := List.range 7
def suc : List Nat := [96,52,32,16,0,0,0]
def rel (x y : Nat) : Bool := (suc[x]?.getD 0).testBit y
def orders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, rem => rem.flatMap (fun x =>
      if rem.any (fun y => rel y x) then []
      else (orders k (rem.filter (· != x))).map (x :: ·))
def exts := orders 7 vs
def majority : List Nat := [1,0,3,2,6,4,5]
def count (x y : Nat) : Nat := (exts.filter (fun e => e.idxOf x < e.idxOf y)).length
def module (m : Nat) : Bool :=
  let selected := vs.filter (m.testBit ·)
  selected.length <= 1 || selected.length == 7 ||
    vs.all (fun x => m.testBit x ||
      selected.all (fun y => selected.all (fun z =>
        rel x y == rel x z && rel y x == rel z x)))
def bD (x y : Nat) : Nat :=
  let d := vs.filter (fun z => rel z y && !rel z x)
  (d.filter (fun z => !d.any (rel z ·))).length
def bU (x y : Nat) : Nat :=
  let u := vs.filter (fun z => rel x z && !rel y z)
  (u.filter (fun z => !u.any (rel · z))).length
def adjacent := majority.zip majority.tail
def pairs := majority.flatMap (fun x => (majority.drop (majority.idxOf x + 1)).map (x, ·))
set_option maxHeartbeats 50000000
set_option maxRecDepth 10000
theorem exact_fixture :
  exts.length = 169 ∧
  pairs.all (fun (x,y) => 169 < 2*count x y) = true ∧
  ((List.range 128).filter module).length = 9 ∧
  (adjacent.map (fun (x,y) => (bD x y,bU x y))) =
     [(0,2),(0,2),(1,1),(1,1),(2,0),(2,0)] ∧
  (adjacent.map (fun (x,y) => count y x)) = [69,73,53,53,73,69] := by decide +kernel
#print axioms exact_fixture
end MathProofs.Research.PrimeAdjacencyFixture
