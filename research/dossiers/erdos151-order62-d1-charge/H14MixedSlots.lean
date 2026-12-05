namespace H14ChargeAtlas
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
end H14ChargeAtlas

namespace H14MixedSlots
open H14ChargeAtlas

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def base (k : Fin 7) (d : Nat) : Bool :=
    (k == 0 && d == 4) || (k == 1 && d == 4) ||
    (k == 3 && d == 3) || (k == 4 && d == 2)

def h13 (k : Fin 7) (u : Fin 8) : Bool :=
    k == 0 || k == 3 || k == 4 || (k == 1 && 3 ≤ deg k u) ||
    (k == 5 && (u == 0 || u == 1 || u == 6 || u == 7))

def h14 (k : Fin 7) (d : Nat) : Nat :=
    if (k == 0 && d == 4) || (k == 1 && d == 4) ||
       (k == 3 && d == 3) || (k == 4 && d == 2) then 20
    else if ((k == 0 || k == 3) && d == 2) || (k == 5 && d == 3) then 10
    else if k == 5 && d == 2 then 5
    else 0

def allSubsets : List (List (Fin 8)) :=
   (List.finRange 256).map (fun i => (List.finRange 8).filter (fun u => i.val.testBit u.val))

def apart (S T : List (Fin 8)) : Bool := S.all (fun u => !T.contains u)
def noEdges (k : Fin 7) (S T : List (Fin 8)) : Bool :=
   S.all (fun u => T.all (fun v => !adj k u v))
def degreeOne (k : Fin 7) (S T : List (Fin 8)) : Bool :=
   S.all (fun v => (T.filter (adj k v)).length ≤ 1)

def tri (k : Fin 7) : Bool :=
  let AA := allSubsets.filter (fun X => X.all (fun v => base k (deg k v)))
  let UU := allSubsets.filter (fun X => X.all (h13 k) && noEdges k X X)
  let BB := allSubsets.filter (fun X => X.all (fun v => 0 < h14 k (deg k v)) && degreeOne k X X)
  UU.all (fun U => BB.all (fun B =>
    !(apart U B && noEdges k U B) || AA.all (fun A =>
      !(apart U A && apart B A && noEdges k U A && degreeOne k B (A ++ B)) ||
      (let amount := 20*A.length + (if k == 5 then 4 else 20)*U.length +
                     (B.map (fun v => h14 k (deg k v))).sum
       amount + 40*(edges k).length ≤ 480 &&
       (!(k == 5) || U.isEmpty || amount + 40*(edges k).length < 480)) )))

theorem mixed : ∀ k : Fin 7, tri k = true := by
  decide +kernel
#print axioms mixed
end H14MixedSlots
