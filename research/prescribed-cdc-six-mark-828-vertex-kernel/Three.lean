import Std.Tactic
namespace RobustSix
def residual : Nat → Nat
  | 0 => 9
  | 1 => 11
  | 2 => 12
  | _ => 13
theorem residual_affine (r : Nat) (hr : r < 4) : residual r ≤ 9+2*r := by
  have hh : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hh with h|h|h|h <;> subst r <;> decide
theorem total_shaft_budget (q r : Nat) (h : 4*q+r ≤ 70) :
    14*q+2*r+9*17 ≤ 395 := by omega
theorem physical_budget (internal : Nat) (h : internal ≤ 18+395) : 2*internal+2 ≤ 828 := by omega
#print axioms residual_affine
#print axioms total_shaft_budget
#print axioms physical_budget
end RobustSix
