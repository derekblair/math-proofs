import Std
namespace K4ExtendedBoundary

def rank4 (connected : Bool) (a b c d : Nat) : Bool :=
  let coords := [a + (if connected then 4*a else 0), b, 4*c, 4*d]
  let span := (List.range 16).map fun m =>
    ((List.range 4).zip coords).foldl
      (fun x (j,y) => if m.testBit j then x ^^^ y else x) 0
  span.eraseDups.length == 16

def check : Bool := [false,true].all fun mode =>
  [1,2,3].all fun a => [1,2,3].all fun b =>
  [1,2,3].all fun c => [1,2,3].all fun d =>
    rank4 mode a b c d == (a != b && c != d)

theorem boundary_factor : check = true := by decide
#print axioms boundary_factor
end K4ExtendedBoundary
