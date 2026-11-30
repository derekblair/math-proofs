import Std

namespace NineMarkFixture
set_option maxRecDepth 16384
set_option maxHeartbeats 0
inductive T where
| leaf (mark stem : Nat)
| fork (stem : Nat) (a b : T)

def stem : T → Nat
| .leaf _ c => c
| .fork c _ _ => c

def proper : T → Bool
| .leaf _ c => (c>0) && (c<4)
| .fork c a b => (c>0) && (c<4) && (c != stem a) && (c != stem b) &&
    (stem a != stem b) && proper a && proper b

def flux (u : Nat) : T → Nat
| .leaf m c => if u == m then c else 0
| .fork _ a b => flux u a ^^^ flux u b

def bit (x : Bool) : Nat := if x then 1 else 0

def cut (pins : Nat) (parent : Bool) : T → Nat
| .leaf m _ => bit ((Nat.testBit pins m) != parent)
| .fork _ a b => min (bit parent + cut pins false a + cut pins false b)
                        (bit (!parent) + cut pins true a + cut pins true b)

def witness : T := (T.fork 1 (T.leaf 2 3) (T.fork 2 (T.fork 3 (T.fork 2 (T.leaf 0 3) (T.leaf 3 1)) (T.fork 1 (T.fork 2 (T.fork 1 (T.fork 3 (T.fork 2 (T.fork 3 (T.fork 2 (T.leaf 1 3) (T.leaf 4 1)) (T.leaf 5 1)) (T.fork 1 (T.fork 2 (T.fork 1 (T.fork 2 (T.fork 1 (T.leaf 2 3) (T.leaf 4 2)) (T.leaf 5 3)) (T.fork 3 (T.leaf 3 2) (T.leaf 4 1))) (T.fork 3 (T.leaf 2 2) (T.leaf 3 1))) (T.leaf 1 3))) (T.fork 1 (T.leaf 1 3) (T.leaf 3 2))) (T.fork 2 (T.fork 1 (T.leaf 1 3) (T.leaf 2 2)) (T.leaf 5 3))) (T.fork 3 (T.leaf 0 1) (T.leaf 4 2))) (T.leaf 0 3))) (T.leaf 5 1)))

example : proper witness = true := by decide
example : stem witness = 1 := by decide
example : ([0,1,2,3,4,5].all fun m =>
  (flux m witness ^^^ (if m == 0 then 1 else 0)) == 0) = true := by decide

def cutList := (List.range 31).map fun s => cut (s+1) (Nat.testBit (s+1) 0) witness
example : cutList = [4, 4, 8, 4, 7, 7, 10, 4, 7, 7, 10, 7, 8, 9, 8, 4, 7, 7, 10, 7, 8, 9, 8, 7, 8, 8, 8, 8, 7, 7, 4] := by decide
example : (cutList.all fun q => decide (q >= 4)) = true := by decide

end NineMarkFixture
