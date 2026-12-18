import Lean
namespace PP12RankThree

def mem (m x : Nat) : Bool := m.testBit x
def subTest (m : Nat) : Bool :=
  mem m 0 &&
  (List.range 8).all (fun x => (List.range 8).all (fun y =>
    !(mem m x && mem m y) || mem m (Nat.xor x y)))

def groupMasks := (List.range 256).filter subTest

theorem subgroups :
  groupMasks = [1,3,5,9,15,17,33,51,65,85,105,129,153,165,195,255] := by decide

def weighted : List (Nat × Nat) :=
  [(1,8),(3,4),(5,4),(9,4),(15,2),(17,4),(33,4),(51,2),
   (65,4),(85,2),(105,2),(129,4),(153,2),(165,2),(195,2),(255,1)]

theorem quotientWeights :
  weighted = groupMasks.map (fun m => (m,8 / ((List.range 8).filter (mem m)).length)) := by decide

def grow (left lo : Nat) (loads : List Nat) : Nat → Nat
  | 0 => if left == 0 then 1 else 0
  | k+1 =>
    if left == 0 then 1 else
      (weighted.map (fun (m,w) =>
        if m < lo || left < w then 0 else
        let sums := loads.zipWith (fun f x => f + if mem m x then w else 0) [1,2,3,4,5,6,7]
        if sums.all (fun f => f ≤ 4) then grow (left-w) m sums k else 0)).sum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernelMultisets : grow 12 0 [0,0,0,0,0,0,0] 12 = 148 := by decide

#print axioms PP12RankThree.subgroups
#print axioms PP12RankThree.quotientWeights
#print axioms PP12RankThree.kernelMultisets
end PP12RankThree
