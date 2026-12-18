import Std
namespace PurePorts

def H : List Nat := [1,2,3]
def cycle2 : Bool := H.all fun a =>
 H.all fun b => if a == b then true else
   (a ^^^ b) != 0 && (a ^^^ b) != b &&
   (((a ^^^ b) ^^^ (b ^^^ a)) == 0)

def cycle3 : Bool := H.all fun a =>
 H.all fun b => H.all fun c => if a == b || b == c || a == c then true else
   (a ^^^ b) != 0 && (b ^^^ c) != 0 && (c ^^^ a) != 0 &&
   (a ^^^ b) != b &&
   (((a ^^^ b) ^^^ (b ^^^ c) ^^^ (c ^^^ a)) == 0)

theorem two_port_permutation : cycle2 = true := by decide
theorem three_port_permutation : cycle3 = true := by decide

theorem distinct_colour_special (a b : Nat)
    (r : a ≠ 0) :
    ¬ (a ^^^ b) = b := by
  have Z : (a ^^^ b) ^^^ b = a := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  intro e
  rw [e, Nat.xor_self] at Z
  exact r Z.symm

#print axioms two_port_permutation
#print axioms three_port_permutation
#print axioms distinct_colour_special
end PurePorts
