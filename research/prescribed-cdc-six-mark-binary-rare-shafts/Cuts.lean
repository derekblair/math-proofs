import Std

namespace RareCutMask

def everyPair : List (Nat × Nat) :=
  (List.range 6).flatMap fun a => ((List.range 6).filter (a < ·)).map fun b => (a,b)

def absent0 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5)]
def absent1 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2)]
def absent2 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,5)]

def lowCuts (absent : List (Nat × Nat)) : List (Nat × Nat) :=
  ((List.range 31).map (· + 1)).filterMap fun m =>
    let k := (everyPair.filter fun (a,b) =>
       !(absent.contains (a,b)) && m.testBit a != m.testBit b).length
    if k < 4 then some (m,k) else none

theorem exceptional_cuts :
   lowCuts absent0 = [(1,0)] ∧
   lowCuts absent1 = [(1,1),(2,3),(4,3)] ∧
   lowCuts absent2 = [(1,1),(2,3),(30,3)] := by decide

theorem guided_model_counts :
   18+20+2*(17*5) = 208 ∧
   18+20+2*((17+2)*4+2) = 194 ∧
   18+20+2*((17+1)*4+1) = 184 := by decide

#print axioms exceptional_cuts
#print axioms guided_model_counts

end RareCutMask
