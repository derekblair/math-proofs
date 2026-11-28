namespace Kind5LowHalf
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def edges : List (Fin 8 × Fin 8) :=
  [(0,3),(0,5),(0,7),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(4,7)]
def adj (u v : Fin 8) : Bool := edges.contains (u,v) || edges.contains (v,u)
def sets : List (List (Fin 8)) :=
  (List.finRange 256).map fun i => (List.finRange 8).filter (fun u => i.val.testBit u.val)
def low (u : Fin 8) : Bool := u == 3 || u == 4
def special (u : Fin 8) : Bool := u == 0 || u == 1 || u == 6 || u == 7
def ordinaryCredit (u : Fin 8) : Nat := if low u then 5 else 10
def safe (A : List (Fin 8)) (v : Fin 8) : Bool :=
  A.all (fun u => u != v && !adj u v)
def own (S : List (Fin 8)) (v : Fin 8) : Bool :=
  (S.filter (adj v)).length ≤ 1
def capacityCheck : Bool :=
  sets.all fun S =>
    let admissible := S.all (own S)
    let credit := (S.map (fun v =>
      if (low v || special v) && (S.filter (adj v)).isEmpty
      then 10 else ordinaryCredit v)).sum
    !admissible || decide (credit ≤ 40)

theorem mixed_cap : capacityCheck = true := by decide +kernel
#print axioms mixed_cap
end Kind5LowHalf
