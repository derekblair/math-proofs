namespace Kind4AbsentLow

/-- In the marked eight-link of kind 4, the four degree-three
sites are paired to four distinct, adjacent degree-two sites. -/
def pairs : List (Fin 8 × Fin 8) := [(2,5),(3,0),(6,1),(7,4)]

def edges : List (Fin 8 × Fin 8) :=
  [(0,3),(0,5),(1,4),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7)]

def degree (u : Fin 8) : Nat :=
  (edges.filter fun e => e.1 == u || e.2 == u).length

def adjacent (u v : Fin 8) : Bool := edges.contains (u,v) || edges.contains (v,u)

theorem pairing :
    pairs.Nodup ∧ (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧
    pairs.all (fun e => adjacent e.1 e.2 && degree e.1 == 3 && degree e.2 == 2) = true ∧
    ∀ u : Fin 8, (degree u = 2 ↔ (pairs.map Prod.snd).contains u = true) ∧
                 (degree u = 3 ↔ (pairs.map Prod.fst).contains u = true) := by
  decide

def selected (code : Fin 256) (u : Fin 8) : Bool :=
  code.val.testBit u.val

/-- A low site can pay its unit, or its unique paired high site
can pay if the low site is not occupied. No condition on
adjacency between the high sites is needed. -/
theorem capacity (code : Fin 256) :
    (pairs.filter fun e => selected code e.2).length +
    (pairs.filter fun e => selected code e.1 && ! selected code e.2).length
      ≤ 4 := by
  revert code
  decide +kernel

#print axioms pairing
#print axioms capacity

end Kind4AbsentLow
