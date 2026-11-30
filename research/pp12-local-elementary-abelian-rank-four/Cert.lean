import Lean
namespace PP12OrderFour

def remainingTypes :=
  (List.range 3).flatMap fun b =>
    (List.range 5).filterMap fun c => if 2*b+c == 4 then some (b,c) else none

theorem remainingFour : remainingTypes = [(0,4),(1,2),(2,0)] := by decide

abbrev Orbits := Nat × Nat × Nat × Nat

def orbitSets (n : Nat) : List Orbits :=
  (List.range (n+1)).flatMap fun a =>
  (List.range (n/2+1)).flatMap fun b =>
  (List.range (n/4+1)).flatMap fun c =>
  (List.range (n/8+1)).filterMap fun d =>
    if a+2*b+4*c+8*d ≤ n then some (a,b,c,d) else none

def size : Orbits → Nat := fun (a,b,c,d) => a+2*b+4*c+8*d
def rankCost : Orbits → Nat := fun (_,b,c,d) => b+2*c+3*d
def sub (s t : Orbits) : Bool :=
  s.1 ≤ t.1 && s.2.1 ≤ t.2.1 && s.2.2.1 ≤ t.2.2.1 && s.2.2.2 ≤ t.2.2.2

def admissibleShapes := (orbitSets 12).filter (fun O => size O == 12)
def upper (O : Orbits) (r : Nat) := (orbitSets 12).any fun S =>
  sub S O && (5 ≤ size S) && (rankCost S ≤ r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rankAtMostFourCheck : admissibleShapes.all (fun O => upper O 4) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rankFourOnlyShape : (admissibleShapes.filter (fun O => !(upper O 3))) = [(0,0,3,0)] := by decide

def stabilizerGenerators :=
  (List.range 4).flatMap fun x =>
    (List.range 4).filterMap fun y =>
      if x != 0 && y != 0 && Nat.xor x y != 0 then some (x,y) else none

theorem generatorList :
  stabilizerGenerators = [(1,2),(1,3),(2,1),(2,3),(3,1),(3,2)] := by decide

#print axioms PP12OrderFour.generatorList
#print axioms PP12OrderFour.remainingFour
#print axioms PP12OrderFour.rankAtMostFourCheck
#print axioms PP12OrderFour.rankFourOnlyShape
end PP12OrderFour
