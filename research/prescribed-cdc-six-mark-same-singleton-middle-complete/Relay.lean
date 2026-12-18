import Lean
namespace SixMarkRelay

def proper : List Nat := (List.range 32).drop 1 |>.take 30
def laminar (S T : Nat) : Bool :=
  let I := S &&& T
  I == 0 || I == S || I == T

/-- A common cut-one clade containing both distinguished labels
    conflicts with complementary clean clades splitting them. -/
theorem complement_clades :
  proper.all (fun S => (S &&& 3 != 3) ||
    proper.all (fun T => (T &&& 3 != 1 && T &&& 3 != 2) ||
      !(laminar S T && laminar S (31 ^^^ T)))) = true := by decide

/-- Two nested-in-S clean clades splitting the distinguished labels
    on opposite sides have disjoint supports. -/
theorem separated_clades :
  proper.all (fun Y => (Y &&& 3 != 1) ||
    proper.all (fun Z => (Z &&& 3 != 2) ||
      !(laminar Y Z) || (Y &&& Z == 0))) = true := by decide

theorem two_ports (p a b q : Fin 4) :
    ((p ^^^ a) ^^^ (q ^^^ b)) = ((a ^^^ b) ^^^ p ^^^ q) := by
  revert p a b q
  decide

def wide : List (Nat × Nat) := [(2,3),(3,2),(5,1),(6,2),(7,3),(8,3),(9,2),(10,1),(12,2),(13,3),(15,1)]

theorem all_second_port_loads :
    (List.range 4).all (fun x => wide.contains (x + 4*(x ^^^ 3),2)) = true := by decide

theorem mixed_child_scalar :
    ([1,3].flatMap (fun x => [1,2].map (fun y => x ^^^ y))).contains 2 = true ∧
    ([1,3].flatMap (fun x => [1,2].map (fun y => x ^^^ y))).contains 3 = true := by decide

#print axioms SixMarkRelay.all_second_port_loads
#print axioms SixMarkRelay.mixed_child_scalar
#print axioms SixMarkRelay.complement_clades
#print axioms SixMarkRelay.separated_clades
#print axioms SixMarkRelay.two_ports
end SixMarkRelay
