import Std.Tactic
namespace Remaining
def shaft : List Nat := [9, 11, 12, 13, 22, 23, 25, 27, 34, 36, 38, 41, 47, 49, 52, 55, 60, 62, 65, 68, 73, 75, 79, 82, 86, 89, 92, 95, 99, 102, 105, 108, 112, 115, 118, 121, 126, 128, 132, 135, 139, 142, 145, 148, 152, 155, 158, 161, 165, 168, 171, 174, 179, 181, 185, 188, 192, 195, 198, 201, 205, 208, 211, 214, 218, 221, 224, 227, 232, 234, 238]
theorem smallEnvelope : (List.range 51).all
    (fun p => decide (4 * (shaft[p]?.getD 0) ≤ 36 + 13*p)) = true := by decide
theorem allEnvelope : (List.range 71).all
    (fun p => decide (25 * (shaft[p]?.getD 0) ≤ 225 + 82*p)) = true := by decide
theorem smallSum (S P B L : Nat) (hp : P ≤ B)
    (h : 4*L ≤ 36*S+13*P) : L ≤ (36*S+13*B)/4 := by omega
theorem allSum (S P B L : Nat) (hp : P ≤ B)
    (h : 25*L ≤ 225*S+82*P) : L ≤ (225*S+82*B)/25 := by omega
def rows : List (Nat × Nat) := [(3,60),(4,55),(5,50),(6,40),(7,31),(8,25),(9,20),(10,19)]
def physical (m B : Nat) : Nat :=
  let s := 2*m-3
  let wordCount := if B ≤ 50 then (36*s+13*B)/4 else (225*s+82*B)/25
  2*(2*m-2+wordCount)+2
theorem max468 : (rows.map fun (m,b) => physical m b).foldl max 0 = 468 := by decide
#print axioms smallEnvelope
#print axioms allEnvelope
#print axioms smallSum
#print axioms allSum
#print axioms max468
end Remaining
