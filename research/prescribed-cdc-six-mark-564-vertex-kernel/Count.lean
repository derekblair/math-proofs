import Std.Tactic
namespace CherryProtected
theorem charge (x cross mincut : Nat) (hx : x + cross + mincut ≤ 4)
    (hcross : 1 ≤ cross) : x ≤ 3 - mincut := by omega
theorem quotientBound (s p q r b : Nat) (h : 4*q+r=p) 
    (hb : p≤b) : 14*q+2*r+9*s ≤ 6*(b/4)+2*b+9*s := by omega
def rows : List (Nat × Nat) := [(2,70),(3,70),(4,65),(5,60),(6,54),(7,48),(8,38),(9,28),(10,25)]
def physical (m b : Nat) : Nat :=
  let s := 2*m-3
  2*(2*m-2+9*s+6*(b/4)+2*b)+2
theorem max564 : (rows.map fun (m,b) => physical m b).foldl max 0 = 564 := by decide
#print axioms charge
#print axioms quotientBound
#print axioms max564
end CherryProtected
