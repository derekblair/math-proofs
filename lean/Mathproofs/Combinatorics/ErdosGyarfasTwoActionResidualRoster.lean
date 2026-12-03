import Mathproofs.Combinatorics.ErdosGyarfasTwoActionResidualThree
import Mathproofs.Combinatorics.ErdosGyarfasTwoActionResidualFive
import Mathproofs.Combinatorics.ErdosGyarfasTwoActionResidualSevenA
import Mathproofs.Combinatorics.ErdosGyarfasTwoActionResidualSevenB
import Mathproofs.Combinatorics.ErdosGyarfasTwoActionResidualElevenA
import Mathproofs.Combinatorics.ErdosGyarfasTwoActionResidualElevenB

/-! Exact finite equality between a compact enumeration of the residual
normalized ladder marker roster and the gains of the checked chart data.
The group-lifting argument and the analytic local atlas are separate. -/
namespace Mathproofs.ErdosGyarfasTwoActionResidual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def firstPosition (predicate : Nat → Bool) (start : Nat) : List Nat → Nat
  | [] => 4
  | a :: rest => if predicate a then start else firstPosition predicate (start + 1) rest

private def rotating (a : Nat) : Bool := a % 2 == 1
private def moving (a : Nat) : Bool := decide (0 < a / 2)

private def comm (a b : Nat) : Bool :=
  (if rotating a then b / 2 else 0) == (if rotating b then a / 2 else 0)

private def indexPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

private def locallyCovered (p : Nat) (r : List Nat) : Bool :=
  indexPairs.any fun (i,j) =>
    let a := gainAt r i
    let b := gainAt r j
    !(comm a b) &&
      ((j - i == 3) ||
       (decide (p > 3) && (j - i == 2) && (gainAt r (i+1) == 0)) ||
       ((p == 11) && (j - i == 1) && rotating a && rotating b))

private def makeRow (i j z a b : Nat) : List Nat :=
  let k := ((List.range 4).filter fun x => !(x == i) && !(x == j)).headD 4
  (List.range 4).map fun x =>
    if x = i then 1 else if x = j then z else if x = k then a else b

private def encoding (p : Nat) (r : List Nat) : Nat :=
  r.foldl (fun a b => 2*p*a+b) 0

private def insertCode (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: rest => if x ≤ y then x :: y :: rest else y :: insertCode x rest

private def sortCodes (xs : List Nat) : List Nat := xs.foldr insertCode []

private def candidateSlice (p i j : Nat) : List Nat :=
  sortCodes ((List.range (2*p)).flatMap fun a => (List.range (2*p)).flatMap fun b =>
    [2,3].filterMap fun z =>
      let r := makeRow i j z a b
      if (firstPosition rotating 0 r == i) && (firstPosition moving 0 r == j) && !(locallyCovered p r)
      then some (encoding p r) else none)

private def chartData : Nat → List Chart
  | 3 => shardThree0 ++ shardThree1 ++ shardThree2 ++ shardThree3 ++ shardThree4 ++ shardThree5
  | 5 => shardFive0 ++ shardFive1 ++ shardFive2 ++ shardFive3 ++ shardFive4 ++ shardFive5 ++ shardFive6 ++ shardFive7 ++ shardFive8 ++ shardFive9
  | 7 => shardSevenA0 ++ shardSevenA1 ++ shardSevenA2 ++ shardSevenA3 ++ shardSevenA4 ++ shardSevenA5 ++ shardSevenA6 ++ shardSevenA7 ++ shardSevenB0 ++ shardSevenB1 ++ shardSevenB2 ++ shardSevenB3 ++ shardSevenB4 ++ shardSevenB5 ++ shardSevenB6 ++ shardSevenB7
  | 11 => shardElevenA0 ++ shardElevenA1 ++ shardElevenA2 ++ shardElevenA3 ++ shardElevenA4 ++ shardElevenA5 ++ shardElevenA6 ++ shardElevenA7 ++ shardElevenA8 ++ shardElevenA9 ++ shardElevenB0 ++ shardElevenB1 ++ shardElevenB2 ++ shardElevenB3 ++ shardElevenB4 ++ shardElevenB5 ++ shardElevenB6 ++ shardElevenB7 ++ shardElevenB8 ++ shardElevenB9
  | _ => []

private def recordedSlice (p i j : Nat) : List Nat :=
  sortCodes (((chartData p).filter fun c =>
    (firstPosition rotating 0 c.gains == i) && (firstPosition moving 0 c.gains == j)).map
    fun c => encoding p c.gains)

private theorem slice3_0_1 : candidateSlice 3 0 1 = recordedSlice 3 0 1 := by decide
private theorem slice3_0_2 : candidateSlice 3 0 2 = recordedSlice 3 0 2 := by decide
private theorem slice3_0_3 : candidateSlice 3 0 3 = recordedSlice 3 0 3 := by decide
private theorem slice3_1_0 : candidateSlice 3 1 0 = recordedSlice 3 1 0 := by decide
private theorem slice3_1_2 : candidateSlice 3 1 2 = recordedSlice 3 1 2 := by decide
private theorem slice3_1_3 : candidateSlice 3 1 3 = recordedSlice 3 1 3 := by decide
private theorem slice3_2_0 : candidateSlice 3 2 0 = recordedSlice 3 2 0 := by decide
private theorem slice3_2_1 : candidateSlice 3 2 1 = recordedSlice 3 2 1 := by decide
private theorem slice3_2_3 : candidateSlice 3 2 3 = recordedSlice 3 2 3 := by decide
private theorem slice3_3_0 : candidateSlice 3 3 0 = recordedSlice 3 3 0 := by decide
private theorem slice3_3_1 : candidateSlice 3 3 1 = recordedSlice 3 3 1 := by decide
private theorem slice3_3_2 : candidateSlice 3 3 2 = recordedSlice 3 3 2 := by decide

theorem fullRoster3 :
    candidateSlice 3 0 1 = recordedSlice 3 0 1 ∧
    candidateSlice 3 0 2 = recordedSlice 3 0 2 ∧
    candidateSlice 3 0 3 = recordedSlice 3 0 3 ∧
    candidateSlice 3 1 0 = recordedSlice 3 1 0 ∧
    candidateSlice 3 1 2 = recordedSlice 3 1 2 ∧
    candidateSlice 3 1 3 = recordedSlice 3 1 3 ∧
    candidateSlice 3 2 0 = recordedSlice 3 2 0 ∧
    candidateSlice 3 2 1 = recordedSlice 3 2 1 ∧
    candidateSlice 3 2 3 = recordedSlice 3 2 3 ∧
    candidateSlice 3 3 0 = recordedSlice 3 3 0 ∧
    candidateSlice 3 3 1 = recordedSlice 3 3 1 ∧
    candidateSlice 3 3 2 = recordedSlice 3 3 2 :=
  ⟨slice3_0_1, slice3_0_2, slice3_0_3, slice3_1_0, slice3_1_2, slice3_1_3, slice3_2_0, slice3_2_1, slice3_2_3, slice3_3_0, slice3_3_1, slice3_3_2⟩

#print axioms fullRoster3

private theorem slice5_0_1 : candidateSlice 5 0 1 = recordedSlice 5 0 1 := by decide
private theorem slice5_0_2 : candidateSlice 5 0 2 = recordedSlice 5 0 2 := by decide
private theorem slice5_0_3 : candidateSlice 5 0 3 = recordedSlice 5 0 3 := by decide
private theorem slice5_1_0 : candidateSlice 5 1 0 = recordedSlice 5 1 0 := by decide
private theorem slice5_1_2 : candidateSlice 5 1 2 = recordedSlice 5 1 2 := by decide
private theorem slice5_1_3 : candidateSlice 5 1 3 = recordedSlice 5 1 3 := by decide
private theorem slice5_2_0 : candidateSlice 5 2 0 = recordedSlice 5 2 0 := by decide
private theorem slice5_2_1 : candidateSlice 5 2 1 = recordedSlice 5 2 1 := by decide
private theorem slice5_2_3 : candidateSlice 5 2 3 = recordedSlice 5 2 3 := by decide
private theorem slice5_3_0 : candidateSlice 5 3 0 = recordedSlice 5 3 0 := by decide
private theorem slice5_3_1 : candidateSlice 5 3 1 = recordedSlice 5 3 1 := by decide
private theorem slice5_3_2 : candidateSlice 5 3 2 = recordedSlice 5 3 2 := by decide

theorem fullRoster5 :
    candidateSlice 5 0 1 = recordedSlice 5 0 1 ∧
    candidateSlice 5 0 2 = recordedSlice 5 0 2 ∧
    candidateSlice 5 0 3 = recordedSlice 5 0 3 ∧
    candidateSlice 5 1 0 = recordedSlice 5 1 0 ∧
    candidateSlice 5 1 2 = recordedSlice 5 1 2 ∧
    candidateSlice 5 1 3 = recordedSlice 5 1 3 ∧
    candidateSlice 5 2 0 = recordedSlice 5 2 0 ∧
    candidateSlice 5 2 1 = recordedSlice 5 2 1 ∧
    candidateSlice 5 2 3 = recordedSlice 5 2 3 ∧
    candidateSlice 5 3 0 = recordedSlice 5 3 0 ∧
    candidateSlice 5 3 1 = recordedSlice 5 3 1 ∧
    candidateSlice 5 3 2 = recordedSlice 5 3 2 :=
  ⟨slice5_0_1, slice5_0_2, slice5_0_3, slice5_1_0, slice5_1_2, slice5_1_3, slice5_2_0, slice5_2_1, slice5_2_3, slice5_3_0, slice5_3_1, slice5_3_2⟩

#print axioms fullRoster5

private theorem slice7_0_1 : candidateSlice 7 0 1 = recordedSlice 7 0 1 := by decide
private theorem slice7_0_2 : candidateSlice 7 0 2 = recordedSlice 7 0 2 := by decide
private theorem slice7_0_3 : candidateSlice 7 0 3 = recordedSlice 7 0 3 := by decide
private theorem slice7_1_0 : candidateSlice 7 1 0 = recordedSlice 7 1 0 := by decide
private theorem slice7_1_2 : candidateSlice 7 1 2 = recordedSlice 7 1 2 := by decide
private theorem slice7_1_3 : candidateSlice 7 1 3 = recordedSlice 7 1 3 := by decide
private theorem slice7_2_0 : candidateSlice 7 2 0 = recordedSlice 7 2 0 := by decide
private theorem slice7_2_1 : candidateSlice 7 2 1 = recordedSlice 7 2 1 := by decide
private theorem slice7_2_3 : candidateSlice 7 2 3 = recordedSlice 7 2 3 := by decide
private theorem slice7_3_0 : candidateSlice 7 3 0 = recordedSlice 7 3 0 := by decide
private theorem slice7_3_1 : candidateSlice 7 3 1 = recordedSlice 7 3 1 := by decide
private theorem slice7_3_2 : candidateSlice 7 3 2 = recordedSlice 7 3 2 := by decide

theorem fullRoster7 :
    candidateSlice 7 0 1 = recordedSlice 7 0 1 ∧
    candidateSlice 7 0 2 = recordedSlice 7 0 2 ∧
    candidateSlice 7 0 3 = recordedSlice 7 0 3 ∧
    candidateSlice 7 1 0 = recordedSlice 7 1 0 ∧
    candidateSlice 7 1 2 = recordedSlice 7 1 2 ∧
    candidateSlice 7 1 3 = recordedSlice 7 1 3 ∧
    candidateSlice 7 2 0 = recordedSlice 7 2 0 ∧
    candidateSlice 7 2 1 = recordedSlice 7 2 1 ∧
    candidateSlice 7 2 3 = recordedSlice 7 2 3 ∧
    candidateSlice 7 3 0 = recordedSlice 7 3 0 ∧
    candidateSlice 7 3 1 = recordedSlice 7 3 1 ∧
    candidateSlice 7 3 2 = recordedSlice 7 3 2 :=
  ⟨slice7_0_1, slice7_0_2, slice7_0_3, slice7_1_0, slice7_1_2, slice7_1_3, slice7_2_0, slice7_2_1, slice7_2_3, slice7_3_0, slice7_3_1, slice7_3_2⟩

#print axioms fullRoster7

private theorem slice11_0_1 : candidateSlice 11 0 1 = recordedSlice 11 0 1 := by decide
private theorem slice11_0_2 : candidateSlice 11 0 2 = recordedSlice 11 0 2 := by decide
private theorem slice11_0_3 : candidateSlice 11 0 3 = recordedSlice 11 0 3 := by decide
private theorem slice11_1_0 : candidateSlice 11 1 0 = recordedSlice 11 1 0 := by decide
private theorem slice11_1_2 : candidateSlice 11 1 2 = recordedSlice 11 1 2 := by decide
private theorem slice11_1_3 : candidateSlice 11 1 3 = recordedSlice 11 1 3 := by decide
private theorem slice11_2_0 : candidateSlice 11 2 0 = recordedSlice 11 2 0 := by decide
private theorem slice11_2_1 : candidateSlice 11 2 1 = recordedSlice 11 2 1 := by decide
private theorem slice11_2_3 : candidateSlice 11 2 3 = recordedSlice 11 2 3 := by decide
private theorem slice11_3_0 : candidateSlice 11 3 0 = recordedSlice 11 3 0 := by decide
private theorem slice11_3_1 : candidateSlice 11 3 1 = recordedSlice 11 3 1 := by decide
private theorem slice11_3_2 : candidateSlice 11 3 2 = recordedSlice 11 3 2 := by decide

theorem fullRoster11 :
    candidateSlice 11 0 1 = recordedSlice 11 0 1 ∧
    candidateSlice 11 0 2 = recordedSlice 11 0 2 ∧
    candidateSlice 11 0 3 = recordedSlice 11 0 3 ∧
    candidateSlice 11 1 0 = recordedSlice 11 1 0 ∧
    candidateSlice 11 1 2 = recordedSlice 11 1 2 ∧
    candidateSlice 11 1 3 = recordedSlice 11 1 3 ∧
    candidateSlice 11 2 0 = recordedSlice 11 2 0 ∧
    candidateSlice 11 2 1 = recordedSlice 11 2 1 ∧
    candidateSlice 11 2 3 = recordedSlice 11 2 3 ∧
    candidateSlice 11 3 0 = recordedSlice 11 3 0 ∧
    candidateSlice 11 3 1 = recordedSlice 11 3 1 ∧
    candidateSlice 11 3 2 = recordedSlice 11 3 2 :=
  ⟨slice11_0_1, slice11_0_2, slice11_0_3, slice11_1_0, slice11_1_2, slice11_1_3, slice11_2_0, slice11_2_1, slice11_2_3, slice11_3_0, slice11_3_1, slice11_3_2⟩

#print axioms fullRoster11

end Mathproofs.ErdosGyarfasTwoActionResidual
