import Lean
namespace PP12RankTwo
abbrev Data := Nat × Nat × Nat × Nat × Nat
def valid (c a x y z : Nat) : Bool :=
  z ≤ y && y ≤ x && c + 2*x ≤ 4 && 4*a+2*(x+y+z)+c == 12
def shapes : List Data :=
 [0,2,4].flatMap fun c =>
 (List.range 4).flatMap fun a =>
 (List.range 3).flatMap fun x =>
 (List.range 3).flatMap fun y =>
 (List.range 3).filterMap fun z => if valid c a x y z then some (c,a,x,y,z) else none
theorem shapeList :
  shapes = [(0,0,2,2,2),(0,1,2,1,1),(0,1,2,2,0),(0,2,1,1,0),
            (0,2,2,0,0),(0,3,0,0,0),(2,1,1,1,1),(2,2,1,0,0),(4,2,0,0,0)] := by decide

def validRaw (c a x y z : Nat) : Bool :=
  c+2*x ≤ 4 && c+2*y ≤ 4 && c+2*z ≤ 4 && 4*a+2*(x+y+z)+c == 12
def rawCount : Nat :=
 (([0,2,4].flatMap fun c =>
 (List.range 4).flatMap fun a =>
 (List.range 3).flatMap fun x =>
 (List.range 3).flatMap fun y =>
 (List.range 3).filter fun z => validRaw c a x y z)).length
theorem rawKernelCounts : rawCount = 19 := by decide
#print axioms PP12RankTwo.shapeList
#print axioms PP12RankTwo.rawKernelCounts
end PP12RankTwo
