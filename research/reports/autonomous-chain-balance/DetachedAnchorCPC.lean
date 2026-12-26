import Lean
namespace DetachedAnchorCPC

theorem binomial_ratio_decreasing (j r : Nat) :
    (j+r+2)*(j+1) ≤ (j+r+1)*(j+2) := by
  simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  omega

theorem hadamard_reverse_tp2 (a b c d e f g h : Nat)
    (h1 : a*d ≤ b*c) (h2 : e*h ≤ f*g) :
    (a*e)*(d*h) ≤ (b*f)*(c*g) := by
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul h1 h2

theorem row_column_scale (a b c d r s t u : Nat)
    (h : a*d ≤ b*c) :
    (r*a*t)*(s*d*u) ≤ (r*b*u)*(s*c*t) := by
  have h' := Nat.mul_le_mul_left (r*s*t*u) h
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'

theorem two_summand_cross (a b c d e f g h : Nat)
    (h1 : a*d ≤ b*c) (h2 : e*h ≤ f*g)
    (h3 : a*h + e*d ≤ b*g + f*c) :
    (a+e)*(d+h) ≤ (b+f)*(c+g) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

#print axioms binomial_ratio_decreasing
#print axioms hadamard_reverse_tp2
#print axioms row_column_scale
#print axioms two_summand_cross
end DetachedAnchorCPC
