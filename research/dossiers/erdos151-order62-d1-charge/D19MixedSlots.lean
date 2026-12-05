namespace D19ChargeAtlas
def edges (i : Fin 7) : List (Fin 8 × Fin 8) :=
  match i.val with
| 0 => [(0,4),(0,6),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7)]
| 1 => [(0,4),(0,5),(0,6),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7)]
| 2 => [(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7)]
| 3 => [(0,4),(0,5),(1,4),(1,7),(2,5),(2,6),(3,6),(3,7),(4,6),(5,7)]
| 4 => [(0,3),(0,5),(1,4),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7)]
| 5 => [(0,3),(0,5),(0,7),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(4,7)]
| 6 => [(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7)]
  | _ => []
def deg (i : Fin 7) (v : Fin 8) : Nat :=
  ((edges i).filter (fun e => e.1 == v || e.2 == v)).length
def adj (i : Fin 7) (v w : Fin 8) : Bool :=
  (edges i).contains (v,w) || (edges i).contains (w,v)
def high (i : Fin 7) : Nat :=
  ((List.finRange 8).filter (fun v => 4 ≤ deg i v)).length
theorem minMax : ∀ i : Fin 7, ∀ v : Fin 8, 2≤deg i v ∧ deg i v≤4 := by decide
end D19ChargeAtlas


namespace E14InactiveD19
open D19ChargeAtlas
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def sets : List (List (Fin 8)) :=
  (List.finRange 256).map fun i => (List.finRange 8).filter (fun u => i.val.testBit u.val)
def role (u : Fin 8) : Bool := u == 0 || u == 1 || u == 6 || u == 7
def gap (A B : List (Fin 8)) : Bool :=
  A.all fun u => B.all fun v => u != v && !adj 5 u v
def ind (A : List (Fin 8)) : Bool :=
  A.all fun u => A.all fun v => !adj 5 u v
def one (B : List (Fin 8)) : Bool :=
  B.all fun v => (B.filter (adj 5 v)).length ≤ 1
def wt (v : Fin 8) : Nat := if deg 5 v == 2 then 5 else 10

def mix5 : Bool :=
  let special := sets.filter (fun A => A.all role && ind A)
  let ordinary := sets.filter one
  special.all (fun F => special.all (fun U =>
    !gap F U || ordinary.all (fun B =>
      !(gap F B && gap U B) ||
      let charge := 10*F.length + 4*U.length + (B.map wt).sum
      decide (charge ≤ 40) &&
      ((F.isEmpty && U.isEmpty) || decide (charge < 40)) )))

theorem h12_h13_h14_kind5 : mix5 = true := by
  decide +kernel

#print axioms h12_h13_h14_kind5
end E14InactiveD19
