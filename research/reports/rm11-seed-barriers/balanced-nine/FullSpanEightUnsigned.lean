/- Exact unsigned witnesses for the full minimum-span case.
The certificate checks the finite Walsh palette and spanning directions.
No claim about signs is made in this file. -/
import Lean

namespace FullSpanEightUnsigned

def chi (x y : Nat) : Int :=
  if ((List.range 8).countP (fun k => (x &&& y).testBit k)) % 2 == 0 then 1 else -1

def walsh (xs : List Nat) (y : Nat) : Int := (xs.map (fun x => chi x y)).sum

def span (axes : List Nat) : List Nat :=
  axes.foldl (fun s y => s ++ s.map (fun x => Nat.xor x y)) [0]

def valid (xs axes : List Nat) : Prop :=
  xs.length = 33 ∧ xs.Nodup ∧ (xs.all (fun x => decide (x < 256))) = true ∧
  xs.foldl Nat.xor 0 = 0 ∧
  ((List.range 256).tail.all (fun y =>
     let w := walsh xs y
     w == 9 || w == 1 || w == -7)) = true ∧
  axes.length = 8 ∧ (axes.all (fun y => walsh xs y == 9)) = true ∧
  ((List.range 256).all (fun y => (span axes).contains y)) = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem witness32 :
    valid [0, 3, 5, 6, 11, 22, 29, 37, 42, 48, 51, 64, 75, 91, 92, 97, 98, 114, 117, 120, 124, 128, 129, 130, 131, 132, 136, 144, 156, 160, 172, 192, 204] [1, 2, 4, 8, 16, 32, 64, 128] := by
  unfold valid
  decide
#print axioms witness32
end FullSpanEightUnsigned
